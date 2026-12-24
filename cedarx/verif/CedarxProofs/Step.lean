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

import CedarxProofs.Scalar
import CedarxProofs.Eq
import CedarxSpec.Thm.VM.SimFrame

/-!
# One step of the Rust VM against one step of `InstrSem`

`RRel` relates a state of the Rust loop (the stack vector and the height `sp`, the program
counter, and the memory) to an `InstrSem.State`. The stack cells hold their values by `CellO`
(`Eq.lean`: records field by field in key order, IP addresses by their bytes), and every
value on the stack is `Canonical`, as `StackRel` in `CedarxSpec/Thm/VM/SimFrame.lean` asks. `StepR` relates what `exec.exec_step`
returns to what `InstrSem.exec1` returns. `EnvR` relates the environment of a run: the
literal table (`la[l]` is the address of literal `l`) and the four request variables (the
entity store is related separately, by `StoreR` in Store.lean); it is a hypothesis of every
step and mentions the memory only, so it holds for the whole run as long as the memory relation
is preserved by the growth of the working arena.

`StepSimW W i op` is the simulation obligation for an abstract instruction `i` whose Rust
instruction is `op`, analogous to `SimOK` in `CedarxSpec/Thm/VM/SimFrame.lean`, when the literal segment
`p.lits` and the literal table `la` satisfy `W` (for `PushRef`: `la[l]? = some a`; for `MkRec`:
the keys of the instruction are strings of the literal segment). `StepSim i op` is the case
`W = True`.
They are stated under the facts `prog.verify` establishes about the instruction (`WfAt`), and
only when the abstract step does not fault: after an abstract fault the Rust may do anything (Verus proves
separately that it does not panic and terminates). Besides `StepR`, a step that continues
must only append to the working arena and keep the length of the stack vector (`Grows`), so
that the relations of the run survive it.

`StepSimS` (StepMore.lean) is `StepSimW` under the entity store relation `StoreR`, for the
instructions that read the store; `StepSimW.toS` embeds the instructions that do not.
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Packed
open Cedar.Spec

namespace CedarxProofs

open Cedarx.Simulate (erase_prim erase_ext apply₁_not_err)

/-- The Rust stack (the list of cells) holds the abstract stack `vs` (head = top): the value
    at depth `d` from the bottom is in cell `d`. -/
def StackR (m : Mem) (cells : List prog.Cell) : List Value → Prop
  | [] => True
  | v :: vs => (∃ c, cells[vs.length]? = some c ∧ CellO m v c) ∧ Canonical v ∧ StackR m cells vs

/-- Related states: the program counters agree, `sp` is the height of the abstract stack, and
    `stack[0..sp]` holds it. -/
structure RRel (m : Mem) (s : Cedarx.InstrSem.State) (stack : alloc.vec.Vec prog.Cell)
    (pc sp : Std.Usize) : Prop where
  hpc : pc.val = s.pc
  hsp : sp.val = s.stack.length
  hle : sp.val ≤ stack.length
  hstack : StackR m stack.val s.stack

/-- Related step results. An abstract fault relates to anything, and anything relates to the
    VM running out of memory; otherwise the Rust continues where the abstract machine
    continues, or stops with the same value or error. -/
def StepR (st rq li : alloc.vec.Vec Std.U8) :
    Cedarx.InstrSem.StepResult →
    exec.Next × alloc.vec.Vec Std.U8 × alloc.vec.Vec prog.Cell × alloc.vec.Vec Std.U32 ×
      alloc.vec.Vec (Std.U32 × Std.U32) → Prop
  | .halt .fault, _ => True
  | _, (.Done (.Err .OutOfMemory), _) => True
  | .next s, (.Go pc sp, wk, stack, _, _) => RRel (Mem.ofVecs st rq li wk) s stack pc sp
  | .halt (.ok v), (.Done (.Ok (.Value c)), wk, _) =>
    CellO (Mem.ofVecs st rq li wk) v c ∧ Canonical v
  | .halt (.err e), (.Done (.Ok (.Error e')), _) => toCedarError e' = e
  | _, _ => False

/-- A step only appends to the working arena and keeps the length of the stack vector,
    whatever its result. -/
def Grows (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
    (x : exec.Next × alloc.vec.Vec Std.U8 × alloc.vec.Vec prog.Cell × alloc.vec.Vec Std.U32 ×
      alloc.vec.Vec (Std.U32 × Std.U32)) : Prop :=
  (∃ xs, x.2.1.val = wk.val ++ xs) ∧ x.2.2.1.length = stack.length

/-- What `prog.verify` establishes about a reachable instruction at height `sp`: it pops at
    most `sp` cells and the height after it fits in the stack. -/
def WfAt (op : prog.Op) (sp : Std.Usize) (stack : alloc.vec.Vec prog.Cell) : Prop :=
  ∃ pop push : Std.U32, prog.effect op = ok (pop, push) ∧ pop.val ≤ sp.val ∧
    sp.val - pop.val + push.val ≤ stack.length

/-- The environment of a run. `la[l]` is the address of literal `l` of `env.lits`; `vars`
    holds the addresses of the four request variables, related by `OCorr`; the context is
    `Canonical`. The entity store relation (for `In`, `GetAttr`, `HasTag`, ...) is the `StoreR`
    hypothesis of `StepSimS` (StepMore.lean). -/
structure EnvR {E : Type} (m : Mem) (env : Cedarx.InstrSem.Env)
    (la : Array UInt32) (EI : exec.Entities E) (vars : exec.Vars) (ents : E) : Prop where
  lits : ∀ (l : Nat) (lit : Cedarx.Lit), env.lits[l]? = some lit →
    ∃ a, la[l]? = some a ∧ OCorr m (Cedarx.Simulate.litValue lit) a
  principal : OCorr m (.prim (.entityUID env.req.principal)) (toU32 vars.principal)
  action : OCorr m (.prim (.entityUID env.req.action)) (toU32 vars.action)
  resource : OCorr m (.prim (.entityUID env.req.resource)) (toU32 vars.resource)
  context : OCorr m (Cedarx.InstrSem.erase (.record env.req.context))
    (toU32 vars.context)
  ctxCanon : Canonical (Cedarx.InstrSem.erase (.record env.req.context))

/-- The simulation obligation for the abstract instruction `i` and the Rust instruction `op`,
    for literal segments and tables satisfying `W`. -/
def StepSimW (W : alloc.vec.Vec Std.U8 → Array UInt32 → Prop) (i : Cedarx.Instr)
    (op : prog.Op) : Prop :=
  ∀ {E : Type} (EI : exec.Entities E) (env : Cedarx.InstrSem.Env)
    (la : Array UInt32) (s : Cedarx.InstrSem.State) (p : prog.Program)
    (st rq wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
    (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
    (vars : exec.Vars) (ents : E) (pc sp : Std.Usize),
    W p.lits la → EnvR (Mem.ofVecs st rq p.lits wk) env la EI vars ents →
    p.ops.val[pc.val]? = some op → WfAt op sp stack →
    RRel (Mem.ofVecs st rq p.lits wk) s stack pc sp →
    Cedarx.InstrSem.exec1 env s i ≠ .halt .fault →
    exec.exec_step EI p st rq wk stack refs fields vars ents pc sp ⦃ r =>
      StepR st rq p.lits (Cedarx.InstrSem.exec1 env s i) r ∧ Grows wk stack r ⦄

/-- The simulation obligation for an instruction that does not read the literal table. -/
abbrev StepSim (i : Cedarx.Instr) (op : prog.Op) : Prop :=
  StepSimW (fun _ _ => True) i op

theorem grows_same {wk : alloc.vec.Vec Std.U8} {stack : alloc.vec.Vec prog.Cell}
    {n : exec.Next} {refs : alloc.vec.Vec Std.U32} {fields : alloc.vec.Vec (Std.U32 × Std.U32)} :
    Grows wk stack (n, wk, stack, refs, fields) :=
  ⟨⟨[], by simp⟩, rfl⟩

theorem grows_set {wk : alloc.vec.Vec Std.U8} {stack : alloc.vec.Vec prog.Cell}
    {n : exec.Next} {refs : alloc.vec.Vec Std.U32} {fields : alloc.vec.Vec (Std.U32 × Std.U32)}
    {i : Std.Usize} {c : prog.Cell} :
    Grows wk stack (n, wk, stack.set i c, refs, fields) :=
  ⟨⟨[], by simp⟩, by simp⟩

/-! ### Values and cells -/

theorem litValue_canonical (lit : Cedarx.Lit) :
    Canonical (Cedarx.Simulate.litValue lit) := by
  cases lit <;> simp [Cedarx.Simulate.litValue, Canonical]

/-- A cell holding a value other than a boolean or a number, by `CellO`. -/
theorem cellO_ref {m : Mem} {v : Value} {c : prog.Cell} (hb : valTag v ≠ 0)
    (hi : isNum (valTag v) = false) :
    CellO m v c ↔ (c.pay.val < 2^32 ∧ toU8 c.tag = valTag v ∧ OCorr m v c.pay.val.toUInt32) := by
  rcases v with ⟨p⟩ | _ | _ | ⟨x⟩
  · cases p <;> simp_all [valTag, CellO]
  · simp [CellO]
  · simp [CellO]
  · cases x <;> simp_all [valTag, CellO]

/-- A boolean or a number (an integer, a decimal, a datetime or a duration). -/
def IsScalar (v : Value) : Prop := (∃ b, v = .prim (.bool b)) ∨ (numOf v).isSome

theorem cellO_of_scalar {m : Mem} {v : Value} {c : prog.Cell} (hs : IsScalar v)
    (h : CellR m v c) : CellO m v c := by
  rcases hs with ⟨b, rfl⟩ | hn
  · exact h
  · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hn
    exact cellO_of_num hi h

/-- `ResR` with `CellO` and `Canonical` for the value pushed. -/
def ResO (m : Mem) : Cedar.Spec.Result Value → core.result.Result prog.Cell exec.Stop → Prop
  | .ok v, .Ok c => CellO m (Cedarx.InstrSem.erase v) c ∧
    Canonical (Cedarx.InstrSem.erase v)
  | .error .typeError, .Err (.Vm .Fault) => True
  | .error e, .Err (.Cedar e') => e ≠ .typeError ∧ toCedarError e' = e
  | _, _ => False

/-- `ResR` gives `ResO` when the value is a boolean or an integer. -/
theorem ResR.toO {m : Mem} {R : Cedar.Spec.Result Value} {r : core.result.Result prog.Cell exec.Stop}
    (h : ResR m R r) (hs : ∀ v, R = .ok v → IsScalar (Cedarx.InstrSem.erase v)) :
    ResO m R r := by
  rcases R with e | v
  · rcases r with c | (e' | f)
    · cases e <;> simp [ResR] at h
    · cases e <;> simp_all [ResR, ResO]
    · cases e <;> cases f <;> simp_all [ResR, ResO]
  · rcases r with c | s
    · simp only [ResR] at h
      have hsv := hs v rfl
      refine ⟨cellO_of_scalar hsv h, ?_⟩
      rcases hsv with ⟨b, hb⟩ | hn
      · rw [hb]; exact canonical_prim _
      · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hn
        rw [eq_numVal hi]; exact numVal_canonical _ _
    · simp [ResR] at h

/-! ### Stack lemmas -/

theorem StackR_set {m : Mem} {c : prog.Cell} :
    ∀ {cells : List prog.Cell} {vs : List Value} {j : Nat}, StackR m cells vs → vs.length ≤ j →
      StackR m (cells.set j c) vs
  | _, [], _, _, _ => trivial
  | cells, v :: vs, j, ⟨⟨c', h1, h2⟩, hk, h3⟩, hj => by
    simp only [List.length_cons] at hj
    refine ⟨⟨c', ?_, h2⟩, hk, StackR_set h3 (by omega)⟩
    rw [List.getElem?_set_ne (by omega)]; exact h1

theorem StackR_push {m : Mem} {cells : List prog.Cell} {vs : List Value} {v : Value}
    {c : prog.Cell} (h : StackR m cells vs) (hl : vs.length < cells.length) (hc : CellO m v c)
    (hcv : Canonical v) :
    StackR m (cells.set vs.length c) (v :: vs) :=
  ⟨⟨c, by rw [List.getElem?_set_self hl], hc⟩, hcv, StackR_set h (Nat.le_refl _)⟩

theorem pc_lt {p : prog.Program} {pc : Std.Usize} {op : prog.Op}
    (h : p.ops.val[pc.val]? = some op) : pc.val < p.ops.length :=
  (List.getElem?_eq_some_iff.mp h).1

theorem pc_lt_max {p : prog.Program} {pc : Std.Usize} {op : prog.Op}
    (h : p.ops.val[pc.val]? = some op) : pc.val < Usize.max :=
  Nat.lt_of_lt_of_le (pc_lt h) (alloc.vec.Vec.len_ineq p.ops)

theorem stack_cons (s : Cedarx.InstrSem.State) (h : 1 ≤ s.stack.length) :
    ∃ v rest, s.stack = v :: rest := by
  cases hs : s.stack with
  | nil => rw [hs] at h; simp at h
  | cons v rest => exact ⟨v, rest, rfl⟩

theorem stack_cons2 (s : Cedarx.InstrSem.State) (h : 2 ≤ s.stack.length) :
    ∃ v2 v1 rest, s.stack = v2 :: v1 :: rest := by
  match hs : s.stack with
  | v2 :: v1 :: rest => exact ⟨v2, v1, rest, rfl⟩
  | [] => rw [hs] at h; simp at h
  | [_] => rw [hs] at h; simp at h

theorem resO_ok {m : Mem} {r : Cedar.Spec.Result Value} {c : prog.Cell} (h : ResO m r (.Ok c)) :
    ∃ v, r = .ok v ∧ CellO m (Cedarx.InstrSem.erase v) c ∧
      Canonical (Cedarx.InstrSem.erase v) := by
  rcases r with e | v
  · cases e <;> simp [ResO] at h
  · exact ⟨v, rfl, h⟩

/-- The state after an instruction that pops to `base`, writes `c` at `base` and continues. -/
theorem go_rel {m : Mem} {stack : alloc.vec.Vec prog.Cell} {rest : List Value} {v : Value}
    {c : prog.Cell} {base next i2 : Std.Usize} {pc : Nat}
    (hrest : StackR m stack.val rest) (hc : CellO m v c) (hcv : Canonical v)
    (hb : base.val = rest.length)
    (hbl : base.val < stack.length) (hn : next.val = pc) (hi2 : i2.val = base.val + 1) :
    RRel m { pc := pc, stack := v :: rest } (stack.set base c) next i2 := by
  refine ⟨hn, by simp; scalar_tac, by scalar_tac, ?_⟩
  rw [alloc.vec.Vec.set_val_eq, hb]
  exact StackR_push hrest (by scalar_tac) hc hcv

/-- The pop and push counts of a well-formed instruction. -/
theorem WfAt.effect {op : prog.Op} {sp : Std.Usize} {stack : alloc.vec.Vec prog.Cell}
    {a b : Std.U32} (hwf : WfAt op sp stack) (he : prog.effect op = ok (a, b)) :
    a.val ≤ sp.val ∧ sp.val - a.val + b.val ≤ stack.length := by
  obtain ⟨pop, push, heff, hpop, hcap⟩ := hwf
  rw [he] at heff
  simp only [ok.injEq, Prod.mk.injEq] at heff
  obtain ⟨rfl, rfl⟩ := heff
  exact ⟨hpop, hcap⟩

/-- The top of a non-empty related stack. -/
theorem RRel.top {m : Mem} {s : Cedarx.InstrSem.State}
    {stack : alloc.vec.Vec prog.Cell} {pc sp : Std.Usize} {v : Value} {rest : List Value}
    (h : RRel m s stack pc sp) (hs : s.stack = v :: rest) :
    sp.val = rest.length + 1 ∧ (∃ c, stack.val[sp.val - 1]? = some c ∧ CellO m v c) ∧
      StackR m stack.val rest := by
  obtain ⟨_, hsp, _, hst⟩ := h
  rw [hs] at hst hsp
  simp only [List.length_cons] at hsp
  obtain ⟨⟨c, h1, h2⟩, _, hrest⟩ := hst
  exact ⟨hsp, ⟨c, by rw [hsp]; exact h1, h2⟩, hrest⟩

/-- The top of a related stack is canonical. -/
theorem RRel.canon1 {m : Mem} {s : Cedarx.InstrSem.State}
    {stack : alloc.vec.Vec prog.Cell} {pc sp : Std.Usize} {v : Value} {rest : List Value}
    (h : RRel m s stack pc sp) (hs : s.stack = v :: rest) : Canonical v := by
  have hst := h.hstack
  rw [hs] at hst
  exact hst.2.1

/-- The two topmost values of a related stack are canonical. -/
theorem RRel.canon2 {m : Mem} {s : Cedarx.InstrSem.State}
    {stack : alloc.vec.Vec prog.Cell} {pc sp : Std.Usize} {v2 v1 : Value} {rest : List Value}
    (h : RRel m s stack pc sp) (hs : s.stack = v2 :: v1 :: rest) : Canonical v1 ∧ Canonical v2 := by
  have hst := h.hstack
  rw [hs] at hst
  exact ⟨hst.2.2.2.1, hst.2.1⟩

/-- The two topmost cells of a related stack. -/
theorem RRel.top2 {m : Mem} {s : Cedarx.InstrSem.State}
    {stack : alloc.vec.Vec prog.Cell} {pc sp : Std.Usize} {v2 v1 : Value} {rest : List Value}
    (h : RRel m s stack pc sp) (hs : s.stack = v2 :: v1 :: rest) :
    sp.val = rest.length + 2 ∧ (∃ c, stack.val[sp.val - 2]? = some c ∧ CellO m v1 c) ∧
      (∃ c, stack.val[sp.val - 1]? = some c ∧ CellO m v2 c) ∧ StackR m stack.val rest := by
  obtain ⟨_, hsp, _, hst⟩ := h
  rw [hs] at hst hsp
  simp only [List.length_cons] at hsp hst
  obtain ⟨⟨c2, h21, h22⟩, _, ⟨c1, h11, h12⟩, _, hrest⟩ := hst
  exact ⟨hsp, ⟨c1, by rw [show sp.val - 2 = rest.length by omega]; exact h11, h12⟩,
    ⟨c2, by rw [show sp.val - 1 = rest.length + 1 by omega]; exact h21, h22⟩, hrest⟩

/-! ### Reading operands and writing results -/

/-- Reading the top cell. -/
theorem read1 {α : Type} {P : α → Prop} (stack : alloc.vec.Vec prog.Cell) (sp : Std.Usize)
    (K : prog.Cell → Std.Result α) (c0 : prog.Cell) (h1 : 1 ≤ sp.val)
    (hle : sp.val ≤ stack.length) (h : stack.val[sp.val - 1]? = some c0) (hk : K c0 ⦃ P ⦄) :
    (do
      let i ← sp - 1#usize
      let c ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice prog.Cell) stack i
      K c) ⦃ P ⦄ := by
  step as ⟨i, hi⟩
  step as ⟨c, hc⟩
  have hc' : stack.val[i.val]? = some c := by rw [hc]; exact List.getElem?_eq_getElem _
  rw [hi, h] at hc'
  obtain rfl := Option.some.inj hc'
  exact hk

/-- Reading the two topmost cells. -/
theorem read2 {α : Type} {P : α → Prop} (stack : alloc.vec.Vec prog.Cell) (sp : Std.Usize)
    (K : prog.Cell → prog.Cell → Std.Result α) (c1 c2 : prog.Cell) (h2 : 2 ≤ sp.val)
    (hle : sp.val ≤ stack.length) (e1 : stack.val[sp.val - 2]? = some c1)
    (e2 : stack.val[sp.val - 1]? = some c2) (hk : K c1 c2 ⦃ P ⦄) :
    (do
      let i ← sp - 2#usize
      let c ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice prog.Cell) stack i
      let i1 ← sp - 1#usize
      let c' ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice prog.Cell) stack i1
      K c c') ⦃ P ⦄ := by
  step as ⟨i, hi⟩
  step as ⟨c, hc⟩
  step as ⟨i1, hi1⟩
  step as ⟨c', hc'⟩
  have q1 : stack.val[i.val]? = some c := by rw [hc]; exact List.getElem?_eq_getElem _
  have q2 : stack.val[i1.val]? = some c' := by rw [hc']; exact List.getElem?_eq_getElem _
  rw [hi, e1] at q1
  rw [hi1, e2] at q2
  obtain rfl := Option.some.inj q1
  obtain rfl := Option.some.inj q2
  exact hk

/-- Pushing `c` (an instruction with no operand). -/
theorem push_frame {st rq li wk : alloc.vec.Vec Std.U8} {stack : alloc.vec.Vec prog.Cell}
    {sp pc : Std.Usize} {s : Cedarx.InstrSem.State}
    {refs : alloc.vec.Vec Std.U32} {fields : alloc.vec.Vec (Std.U32 × Std.U32)}
    {X : Std.Result prog.Cell} {v : Value}
    (hrel : RRel (Mem.ofVecs st rq li wk) s stack pc sp) (hcap : sp.val < stack.length)
    (hpcl : pc.val < Usize.max) (hX : X ⦃ c => CellO (Mem.ofVecs st rq li wk) v c ⦄)
    (hcv : Canonical v) :
    (do
      let c ← X
      let (n, stack1) ← exec.push stack sp pc c
      ok (n, wk, stack1, refs, fields)) ⦃ out =>
      StepR st rq li (Cedarx.InstrSem.push s v) out ∧ Grows wk stack out ⦄ := by
  obtain ⟨hpc, hsp, hle, hst⟩ := hrel
  refine WP.spec_bind hX ?_
  intro c hc
  unfold exec.push
  step as ⟨x, hx1, hx2⟩
  rcases x with ⟨x1, back⟩
  simp only at hx2; subst hx2
  step*
  simp only [Cedarx.InstrSem.push, StepR]
  refine ⟨⟨by scalar_tac, by simp only [List.length_cons]; scalar_tac, by scalar_tac, ?_⟩, grows_set⟩
  rw [alloc.vec.Vec.set_val_eq, hsp]
  exact StackR_push hst (by scalar_tac) hc hcv

/-- Writing the result `r` at `base` (or stopping), related to the Cedar result `R`. -/
theorem put_at_frame {st rq li wk : alloc.vec.Vec Std.U8} {stack : alloc.vec.Vec prog.Cell}
    {refs : alloc.vec.Vec Std.U32} {fields : alloc.vec.Vec (Std.U32 × Std.U32)}
    {s : Cedarx.InstrSem.State} {rest : List Value} {R : Cedar.Spec.Result Value}
    {r : core.result.Result prog.Cell exec.Stop} {base pc : Std.Usize}
    (hres : ResO (Mem.ofVecs st rq li wk) R r)
    (hrest : StackR (Mem.ofVecs st rq li wk) stack.val rest) (hb : base.val = rest.length)
    (hbl : base.val < stack.length) (hpc : pc.val = s.pc) (hpcl : pc.val < Usize.max) :
    (do
      let (n, stack1) ← exec.put_at stack base pc r
      ok (n, wk, stack1, refs, fields)) ⦃ out =>
      StepR st rq li (Cedarx.InstrSem.finish s rest R) out ∧
        Grows wk stack out ⦄ := by
  unfold exec.put_at
  rcases r with c | (e | f)
  · obtain ⟨v, rfl, hcv, hcan⟩ := resO_ok hres
    step as ⟨x, hx1, hx2⟩
    rcases x with ⟨x1, back⟩
    simp only at hx2; subst hx2
    step*
    simp only [Cedarx.InstrSem.finish, StepR]
    exact ⟨go_rel hrest hcv hcan hb hbl (by scalar_tac) (by scalar_tac), grows_set⟩
  · rcases R with e' | v
    · simp only [ResO] at hres
      rcases e' <;> simp_all [Cedarx.InstrSem.finish, StepR, grows_same]
    · simp [ResO] at hres
  · rcases R with e' | v
    · rcases e' <;> rcases f <;>
        simp_all [Cedarx.InstrSem.finish, StepR, ResO, grows_same]
    · simp [ResO] at hres

/-- `put_at` for a one-operand instruction. -/
theorem put1_frame {st rq li wk : alloc.vec.Vec Std.U8} {stack : alloc.vec.Vec prog.Cell}
    {refs : alloc.vec.Vec Std.U32} {fields : alloc.vec.Vec (Std.U32 × Std.U32)}
    {s : Cedarx.InstrSem.State} {rest : List Value} {R : Cedar.Spec.Result Value}
    {r : core.result.Result prog.Cell exec.Stop} {sp pc : Std.Usize}
    (hres : ResO (Mem.ofVecs st rq li wk) R r)
    (hrest : StackR (Mem.ofVecs st rq li wk) stack.val rest) (hsp : sp.val = rest.length + 1)
    (hle : sp.val ≤ stack.length) (hpc : pc.val = s.pc) (hpcl : pc.val < Usize.max) :
    (do
      let (n, stack1) ← exec.put1 stack sp pc r
      ok (n, wk, stack1, refs, fields)) ⦃ out =>
      StepR st rq li (Cedarx.InstrSem.finish s rest R) out ∧
        Grows wk stack out ⦄ := by
  unfold exec.put1
  simp only [Std.bind_assoc]
  step as ⟨i, hi⟩
  exact put_at_frame hres hrest (by scalar_tac) (by scalar_tac) hpc hpcl

/-- `put_at` for a two-operand instruction. -/
theorem put2_frame {st rq li wk : alloc.vec.Vec Std.U8} {stack : alloc.vec.Vec prog.Cell}
    {refs : alloc.vec.Vec Std.U32} {fields : alloc.vec.Vec (Std.U32 × Std.U32)}
    {s : Cedarx.InstrSem.State} {rest : List Value} {R : Cedar.Spec.Result Value}
    {r : core.result.Result prog.Cell exec.Stop} {sp pc : Std.Usize}
    (hres : ResO (Mem.ofVecs st rq li wk) R r)
    (hrest : StackR (Mem.ofVecs st rq li wk) stack.val rest) (hsp : sp.val = rest.length + 2)
    (hle : sp.val ≤ stack.length) (hpc : pc.val = s.pc) (hpcl : pc.val < Usize.max) :
    (do
      let (n, stack1) ← exec.put2 stack sp pc r
      ok (n, wk, stack1, refs, fields)) ⦃ out =>
      StepR st rq li (Cedarx.InstrSem.finish s rest R) out ∧
        Grows wk stack out ⦄ := by
  unfold exec.put2
  simp only [Std.bind_assoc]
  step as ⟨i, hi⟩
  exact put_at_frame hres hrest (by scalar_tac) (by scalar_tac) hpc hpcl

/-! ### Cells -/

theorem tag_bool_iff {m : Mem} {v : Value} {c : prog.Cell} (h : CellR m v c) :
    c.tag = mem.TAG_BOOL ↔ ∃ b, v = .prim (.bool b) := by
  have ht := h.tag_val
  constructor
  · intro e
    apply valTag_bool
    apply UInt8.toNat_inj.mp
    rw [← ht, e]; simp [mem.TAG_BOOL]
  · rintro ⟨b, rfl⟩
    apply (UScalar.eq_equiv _ _).mpr
    rw [ht]; simp [mem.TAG_BOOL]; rfl

/-- `num1 c t` reads a number of tag `t`, or faults. -/
theorem num1_spec {m : Mem} {v : Value} {c : prog.Cell} (h : CellR m v c) (t : Std.U8)
    (ht : isNum (toU8 t) = true) :
    exec.num1 c t ⦃ r => (v = numVal (toU8 t) (toI64 (UScalar.hcast .I64 c.pay)) ∧
        r = .Ok (UScalar.hcast .I64 c.pay)) ∨
      (r = .Err (.Vm .Fault) ∧ ¬ ∃ a, v = numVal (toU8 t) a) ⦄ := by
  unfold exec.num1
  by_cases e : c.tag = t
  · subst e
    simp only [↓reduceIte, exec.int_of, bind_ok, WP.spec_ok]
    exact .inl ⟨(h.numVal ht).1, trivial⟩
  · simp only [e, ↓reduceIte, exec.fault, WP.spec_ok]
    refine .inr ⟨trivial, fun ⟨a, ha⟩ => e ?_⟩
    apply toU8_inj
    have h1 : toU8 c.tag = valTag v := by
      apply UInt8.toNat_inj.mp; rw [toU8_toNat, h.tag_val]
    rw [h1, ha, (numOf_numVal ht a).2]

theorem toU8_cases_tags (t : Std.U8) :
    (t = mem.TAG_INT ↔ toU8 t = TAG_INT) ∧ (t = mem.TAG_DEC ↔ toU8 t = TAG_DEC) ∧
    (t = mem.TAG_DT ↔ toU8 t = TAG_DT) ∧ (t = mem.TAG_DUR ↔ toU8 t = TAG_DUR) := by
  refine ⟨⟨fun h => h ▸ toU8_TAG_INT, fun h => toU8_inj (h.trans toU8_TAG_INT.symm)⟩,
    ⟨fun h => h ▸ toU8_TAG_DEC, fun h => toU8_inj (h.trans toU8_TAG_DEC.symm)⟩,
    ⟨fun h => h ▸ toU8_TAG_DT, fun h => toU8_inj (h.trans toU8_TAG_DT.symm)⟩,
    ⟨fun h => h ▸ toU8_TAG_DUR, fun h => toU8_inj (h.trans toU8_TAG_DUR.symm)⟩⟩

/-- How a two-operand number instruction reads its operands. -/
def fetch2 : prog.Op → prog.Cell → prog.Cell →
    Std.Result (core.result.Result (Std.I64 × Std.I64) exec.Stop)
  | .Lt, c1, c2 | .Le, c1, c2 => exec.cmps c1 c2
  | .DecLt, c1, c2 | .DecLe, c1, c2 | .DecGt, c1, c2 | .DecGe, c1, c2 =>
    exec.nums c1 c2 mem.TAG_DEC mem.TAG_DEC
  | .DtOffset, c1, c2 => exec.nums c1 c2 mem.TAG_DT mem.TAG_DUR
  | .DtSince, c1, c2 => exec.nums c1 c2 mem.TAG_DT mem.TAG_DT
  | _, c1, c2 => exec.ints c1 c2

/-- The operands of a two-operand number instruction are read, or the instruction faults. -/
def Fetch2Post (op : prog.Op) (v1 v2 : Value) (c1 c2 : prog.Cell)
    (r : core.result.Result (Std.I64 × Std.I64) exec.Stop) : Prop :=
  (∃ t1 t2, Tags2 op t1 t2 ∧ v1 = numVal t1 (toI64 (UScalar.hcast .I64 c1.pay)) ∧
      v2 = numVal t2 (toI64 (UScalar.hcast .I64 c2.pay)) ∧
      r = .Ok (UScalar.hcast .I64 c1.pay, UScalar.hcast .I64 c2.pay)) ∨
    (r = .Err (.Vm .Fault) ∧ ¬ ∃ t1 t2 a b, Tags2 op t1 t2 ∧ v1 = numVal t1 a ∧ v2 = numVal t2 b)

theorem toU8_tag {m : Mem} {v : Value} {c : prog.Cell} (h : CellR m v c) :
    toU8 c.tag = valTag v := by
  apply UInt8.toNat_inj.mp; rw [toU8_toNat, h.tag_val]

theorem nums_spec {m : Mem} {v1 v2 : Value} {c1 c2 : prog.Cell} (h1 : CellR m v1 c1)
    (h2 : CellR m v2 c2) (op : prog.Op) (t1 t2 : Std.U8)
    (hT : ∀ u1 u2, Tags2 op u1 u2 ↔ u1 = toU8 t1 ∧ u2 = toU8 t2)
    (hn1 : isNum (toU8 t1) = true) (hn2 : isNum (toU8 t2) = true) :
    exec.nums c1 c2 t1 t2 ⦃ r => Fetch2Post op v1 v2 c1 c2 r ⦄ := by
  unfold exec.nums Fetch2Post
  have e1 := toU8_tag h1
  have e2 := toU8_tag h2
  by_cases a1 : c1.tag = t1
  · by_cases a2 : c2.tag = t2
    · subst a1 a2
      simp only [↓reduceIte, exec.int_of, bind_ok, WP.spec_ok]
      exact .inl ⟨_, _, (hT _ _).mpr ⟨rfl, rfl⟩, (h1.numVal hn1).1, (h2.numVal hn2).1, trivial⟩
    · simp only [a1, a2, ↓reduceIte, exec.fault, WP.spec_ok]
      refine .inr ⟨trivial, fun ⟨u1, u2, a, b, hu, _, hv2⟩ => a2 (toU8_inj ?_)⟩
      obtain ⟨-, rfl⟩ := (hT _ _).mp hu
      rw [e2, hv2, (numOf_numVal hn2 b).2]
  · simp only [a1, ↓reduceIte, exec.fault, WP.spec_ok]
    refine .inr ⟨trivial, fun ⟨u1, u2, a, b, hu, hv1, _⟩ => a1 (toU8_inj ?_)⟩
    obtain ⟨rfl, -⟩ := (hT _ _).mp hu
    rw [e1, hv1, (numOf_numVal hn1 a).2]

theorem cmp_ok_eq (t1 t2 : Std.U8) :
    exec.cmp_ok t1 t2 = ok (decide (toU8 t1 = toU8 t2 ∧
      (toU8 t1 = TAG_INT ∨ toU8 t1 = TAG_DT ∨ toU8 t1 = TAG_DUR))) := by
  unfold exec.cmp_ok
  have e : (t1 = t2) ↔ (toU8 t1 = toU8 t2) := ⟨fun h => h ▸ rfl, toU8_inj⟩
  obtain ⟨i1, -, i3, i4⟩ := toU8_cases_tags t1
  by_cases h : toU8 t1 = toU8 t2
  · simp only [e, h, ↓reduceIte, i1, i3, i4, true_and]
    by_cases a : toU8 t2 = TAG_INT <;> by_cases b : toU8 t2 = TAG_DT <;> simp_all
  · simp only [e, h, ↓reduceIte, false_and, decide_false]

theorem cmps_spec {m : Mem} {v1 v2 : Value} {c1 c2 : prog.Cell} (h1 : CellR m v1 c1)
    (h2 : CellR m v2 c2) (op : prog.Op) (hop : op = .Lt ∨ op = .Le) :
    exec.cmps c1 c2 ⦃ r => Fetch2Post op v1 v2 c1 c2 r ⦄ := by
  have hT : ∀ u1 u2, Tags2 op u1 u2 ↔ u1 = u2 ∧ (u1 = TAG_INT ∨ u1 = TAG_DT ∨ u1 = TAG_DUR) := by
    rcases hop with rfl | rfl <;> intro u1 u2 <;> rfl
  unfold exec.cmps Fetch2Post
  rw [cmp_ok_eq]
  simp only [bind_ok]
  have e1 := toU8_tag h1
  have e2 := toU8_tag h2
  split
  · rename_i hc
    simp only [decide_eq_true_eq] at hc
    obtain ⟨heq, hk⟩ := hc
    have hn : isNum (toU8 c1.tag) = true := by rcases hk with h | h | h <;> rw [h] <;> decide
    simp only [exec.int_of, bind_ok, WP.spec_ok]
    exact .inl ⟨_, _, (hT _ _).mpr ⟨heq, hk⟩, (h1.numVal hn).1, (h2.numVal (heq ▸ hn)).1, trivial⟩
  · rename_i hc
    simp only [exec.fault, WP.spec_ok]
    refine .inr ⟨trivial, fun ⟨u1, u2, a, b, hu, hv1, hv2⟩ => hc ?_⟩
    obtain ⟨rfl, hk⟩ := (hT _ _).mp hu
    have hn : isNum u1 = true := by rcases hk with h | h | h <;> rw [h] <;> decide
    rw [e1, e2, hv1, hv2, (numOf_numVal hn a).2, (numOf_numVal hn b).2]
    simpa using hk

/-- The operands of a two-operand number instruction. -/
theorem fetch2_spec {m : Mem} {v1 v2 : Value} {c1 c2 : prog.Cell} (h1 : CellR m v1 c1)
    (h2 : CellR m v2 c2) (op : prog.Op) (hop : op = .Lt ∨ op = .Le ∨ op = .Add ∨ op = .Sub ∨
      op = .Mul ∨ op = .DecLt ∨ op = .DecLe ∨ op = .DecGt ∨ op = .DecGe ∨ op = .DtOffset ∨
      op = .DtSince) :
    fetch2 op c1 c2 ⦃ r => Fetch2Post op v1 v2 c1 c2 r ⦄ := by
  have i := toU8_TAG_INT; have d := toU8_TAG_DEC; have t := toU8_TAG_DT; have u := toU8_TAG_DUR
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cmps_spec h1 h2 _ (.inl rfl)
  · exact cmps_spec h1 h2 _ (.inr rfl)
  case inr.inr.inl | inr.inr.inr.inl | inr.inr.inr.inr.inl =>
    simp only [fetch2, exec.ints]
    exact nums_spec h1 h2 _ _ _ (by intro u1 u2; simp [Tags2, i]) (by simp [i]) (by simp [i])
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inl =>
    exact nums_spec h1 h2 _ _ _ (by intro u1 u2; simp [Tags2, t, u]) (by simp [t]) (by simp [u])
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr =>
    exact nums_spec h1 h2 _ _ _ (by intro u1 u2; simp [Tags2, t]) (by simp [t]) (by simp [t])
  all_goals
    exact nums_spec h1 h2 _ _ _ (by intro u1 u2; simp [Tags2, d]) (by simp [d]) (by simp [d])

/-- A cell built by `cref` holds the value at its address, by `CellO`. -/
theorem cref_ocorr (m : Mem) (t : Std.U8) (a : Std.U32) (v : Value) (ht : toU8 t = valTag v)
    (hb : valTag v ≠ 0) (hi : isNum (valTag v) = false) (h : OCorr m v (toU32 a)) :
    exec.cref t a ⦃ c => CellO m v c ⦄ := by
  unfold exec.cref
  simp only [lift, bind_ok, WP.spec_ok]
  rw [cellO_ref hb hi]
  simp only [U32.cast_U64_val_eq, toU32_eq_toUInt32]
  exact ⟨by scalar_tac, ht, h⟩

/-- `cell_from` on an address holding `v` by `OCorr` gives a cell holding `v` by `CellO`. -/
theorem cell_from_ocorr (st rq li wk : alloc.vec.Vec Std.U8) (x : Std.U32) (v : Value)
    (h : OCorr (Mem.ofVecs st rq li wk) v (toU32 x)) :
    exec.cell_from st rq li wk x ⦃ c => CellO (Mem.ofVecs st rq li wk) v c ⦄ := by
  have hm := h.mcorr
  have ht := hm.tag
  rw [tag_ofVecs] at ht
  by_cases hn : isNum (valTag v) = true
  · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (isNum_valTag.mp hn)
    exact WP.spec_mono (cell_from_corr st rq li wk x v hm) (fun c hc => cellO_of_num hi hc)
  unfold exec.cell_from
  simp only [is_num_eq]
  step*
  · have htv : valTag v = 0 := by
      rw [← ht, ← o_post, ← s_post, ← t_post, ‹t = mem.TAG_BOOL›, toU8_TAG_BOOL]
    obtain ⟨b', rfl⟩ := valTag_bool htv
    have hb : b = b' := by
      simp only [MCorr, Mem.readBool, seg_ofVecs, off_toU32] at hm
      rw [b_post, s_post, o_post]; exact hm.2.2
    subst hb
    unfold exec.cbool
    cases b <;> simp [CellO, CellR, mem.TAG_BOOL]
  · have htv : toU8 t = valTag v := by rw [← ht, ← o_post, ← s_post, ← t_post]
    have h0 : valTag v ≠ 0 := by
      rw [← htv, ← toU8_TAG_BOOL]; intro e; exact ‹¬t = mem.TAG_BOOL› (toU8_inj e)
    have h1 : isNum (valTag v) = false := by simpa using hn
    unfold exec.cref
    step*
    rw [cellO_ref h0 h1]
    simp only [i_post, U32.cast_U64_val_eq, toU32_eq_toUInt32]
    exact ⟨by scalar_tac, htv, h⟩

theorem cbool_ocorr (m : Mem) (b b' : Bool) (h : b = b') :
    exec.cbool b ⦃ c => CellO m (.prim (.bool b')) c ⦄ := cbool_corr m b b' h

theorem cint_ocorr (m : Mem) (x : Std.I64) (i : Int64) (h : toI64 x = i) :
    exec.cint x ⦃ c => CellO m (.prim (.int i)) c ⦄ := cint_corr m x i h

theorem cnum_ocorr (m : Mem) (t : Std.U8) (x : Std.I64) (ht : isNum (toU8 t) = true) :
    exec.cnum t x ⦃ c => CellO m (numVal (toU8 t) (toI64 x)) c ⦄ :=
  WP.spec_mono (cnum_corr m t x ht) (fun c hc => cellO_of_num (numOf_numVal ht _).1 hc)

/-! ### Instructions without operands -/

theorem stepSim_pushBool (b : Bool) : StepSim (.pushBool b) (.PushBool b) := by
  intro E EI env la s p st rq wk stack refs fields vars ents pc sp _ _ hop hwf hrel hnf
  have hcap := (hwf.effect rfl).2
  rw [exec.exec_step, idx_some hop, bind_ok]
  exact push_frame hrel (by simp at hcap; omega) (pc_lt_max hop) (cbool_ocorr _ b b rfl)
    (canonical_prim _)

theorem stepSim_pushInt (k : Std.I64) : StepSim (.pushInt (toI64 k)) (.PushInt k) := by
  intro E EI env la s p st rq wk stack refs fields vars ents pc sp _ _ hop hwf hrel hnf
  have hcap := (hwf.effect rfl).2
  rw [exec.exec_step, idx_some hop, bind_ok]
  exact push_frame hrel (by simp at hcap; omega) (pc_lt_max hop) (cint_ocorr _ k (toI64 k) rfl)
    (canonical_prim _)

theorem stepSim_pushNum (t : Std.U8) (k : Std.I64) (ht : isNum (toU8 t) = true) (kd : Cedarx.NumKind)
    (hk : kd.value (toI64 k) = numVal (toU8 t) (toI64 k)) :
    StepSim (.pushNum kd (toI64 k)) (.PushNum t k) := by
  intro E EI env la s p st rq wk stack refs fields vars ents pc sp _ _ hop hwf hrel hnf
  have hcap := (hwf.effect rfl).2
  rw [exec.exec_step, idx_some hop, bind_ok]
  simp only [Cedarx.InstrSem.exec1, hk]
  exact push_frame hrel (by simp at hcap; omega) (pc_lt_max hop) (cnum_ocorr _ t k ht)
    (numVal_canonical _ _)

theorem litValue_tag (lit : Cedarx.Lit) :
    valTag (Cedarx.Simulate.litValue lit) ≠ 0 ∧
    isNum (valTag (Cedarx.Simulate.litValue lit)) = false := by
  cases lit <;> simp [Cedarx.Simulate.litValue, valTag] <;> decide

/-- `PushRef(t, a)` against an abstract push of literal `l` (`sel` is `strLit`, `uidLit` or
    `ipLit`), when `a` is the address of literal `l`. -/
theorem stepSim_pushLit (t : Std.U8) (l : Nat) (a : Std.U32) (i : Cedarx.Instr)
    (sel : Array Cedarx.Lit → Nat → Option Value)
    (hi : ∀ env s, Cedarx.InstrSem.exec1 env s i =
      Cedarx.InstrSem.pushLit s (sel env.lits l))
    (hsel : ∀ lits v, sel lits l = some v → ∃ lit, lits[l]? = some lit ∧
      v = Cedarx.Simulate.litValue lit ∧ toU8 t = valTag v) :
    StepSimW (fun _ la => la[l]? = some (toU32 a)) i (.PushRef t a) := by
  intro E EI env la s p st rq wk stack refs fields vars ents pc sp hW henv hop hwf hrel hnf
  have hcap := (hwf.effect rfl).2
  have hpcl := pc_lt_max hop
  rw [exec.exec_step, idx_some hop, bind_ok]
  rw [hi]
  rcases hs : sel env.lits l with _ | v
  · exact absurd (by rw [hi, hs]; rfl) hnf
  · obtain ⟨lit, hl, rfl, htag⟩ := hsel _ _ hs
    obtain ⟨a', ha', hm⟩ := henv.lits l lit hl
    rw [hW] at ha'; cases ha'
    simp only [Cedarx.InstrSem.pushLit]
    exact push_frame hrel (by simp at hcap; omega) hpcl
      (cref_ocorr _ t a _ htag (litValue_tag lit).1 (litValue_tag lit).2 hm)
      (litValue_canonical lit)

theorem stepSim_pushStr (l : Nat) (a : Std.U32) :
    StepSimW (fun _ la => la[l]? = some (toU32 a)) (.pushStr l) (.PushRef mem.TAG_STR a) := by
  refine stepSim_pushLit _ l a _ Cedarx.InstrSem.strLit (fun _ _ => rfl) ?_
  intro lits v h
  simp only [Cedarx.InstrSem.strLit] at h
  split at h
  · rename_i str hl; cases h
    exact ⟨_, hl, rfl, by simp [valTag, mem.TAG_STR]; rfl⟩
  · cases h

theorem stepSim_pushUid (l : Nat) (a : Std.U32) :
    StepSimW (fun _ la => la[l]? = some (toU32 a)) (.pushUid l) (.PushRef mem.TAG_UID a) := by
  refine stepSim_pushLit _ l a _ Cedarx.InstrSem.uidLit (fun _ _ => rfl) ?_
  intro lits v h
  simp only [Cedarx.InstrSem.uidLit] at h
  split at h
  · rename_i u hl; cases h
    exact ⟨_, hl, rfl, by simp [valTag, mem.TAG_UID]; rfl⟩
  · cases h

theorem stepSim_pushIp (l : Nat) (a : Std.U32) :
    StepSimW (fun _ la => la[l]? = some (toU32 a)) (.pushIp l) (.PushRef mem.TAG_IP a) := by
  refine stepSim_pushLit _ l a _ Cedarx.InstrSem.ipLit (fun _ _ => rfl) ?_
  intro lits v h
  simp only [Cedarx.InstrSem.ipLit] at h
  split at h
  · rename_i ip hl; cases h
    exact ⟨_, hl, rfl, by simp [valTag, mem.TAG_IP]; rfl⟩
  · cases h

/-- The request variable of the Rust ISA. -/
def toVar : prog.Var → Var
  | .Principal => .principal
  | .Action => .action
  | .Resource => .resource
  | .Context => .context

theorem valTag_erase_record (r : Cedar.Data.Map Attr Value) :
    valTag (Cedarx.InstrSem.erase (.record r)) = TAG_REC := by
  rcases r with ⟨kvs⟩
  simp [Cedarx.InstrSem.erase, valTag]

theorem stepSim_loadVar (v : prog.Var) : StepSim (.loadVar (toVar v)) (.LoadVar v) := by
  intro E EI env la s p st rq wk stack refs fields vars ents pc sp _ henv hop hwf hrel hnf
  have hcap := (hwf.effect rfl).2
  rw [exec.exec_step, idx_some hop, bind_ok]
  have huid : ∀ (u : EntityUID) (x : Std.U32),
      OCorr (Mem.ofVecs st rq p.lits wk) (.prim (.entityUID u)) (toU32 x) →
      exec.cref mem.TAG_UID x ⦃ c => CellO (Mem.ofVecs st rq p.lits wk) (.prim (.entityUID u)) c ⦄ :=
    fun u x h => cref_ocorr _ _ x _ (by simp [valTag, mem.TAG_UID]; rfl) (by simp only [valTag]; decide)
      (by simp only [valTag]; decide) h
  cases v <;> simp only [Cedarx.InstrSem.exec1, toVar,
    Cedarx.InstrSem.varValue]
  · exact push_frame hrel (by simp at hcap; omega) (pc_lt_max hop) (huid _ _ henv.principal)
      (canonical_prim _)
  · exact push_frame hrel (by simp at hcap; omega) (pc_lt_max hop) (huid _ _ henv.action)
      (canonical_prim _)
  · exact push_frame hrel (by simp at hcap; omega) (pc_lt_max hop) (huid _ _ henv.resource)
      (canonical_prim _)
  · have ht := valTag_erase_record env.req.context
    exact push_frame hrel (by simp at hcap; omega) (pc_lt_max hop)
      (cref_ocorr _ _ _ _ (by rw [ht]; simp [mem.TAG_REC]; rfl) (by rw [ht]; decide)
        (by rw [ht]; decide) henv.context) henv.ctxCanon

theorem stepSim_raise (e : prog.CedarError) : StepSim (.raise (toCedarError e)) (.Raise e) := by
  intro E EI env la s p st rq wk stack refs fields vars ents pc sp _ _ hop hwf hrel hnf
  simp only [exec.exec_step, idx_some hop, bind_ok, WP.spec_ok,
    Cedarx.InstrSem.exec1, StepR]
  exact ⟨trivial, grows_same⟩

/-! ### Shared values: `Dup` and `Nip` -/

/-- The cell of the value `k` below the top. -/
theorem StackR_get {m : Mem} {cells : List prog.Cell} :
    ∀ {vs : List Value} {k : Nat} {v : Value}, StackR m cells vs → vs[k]? = some v →
      (∃ c, cells[vs.length - 1 - k]? = some c ∧ CellO m v c) ∧ Canonical v
  | [], _, _, _, h => by simp at h
  | w :: ws, 0, v, ⟨hw, hc, _⟩, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simpa using And.intro hw hc
  | w :: ws, k + 1, v, ⟨_, _, hws⟩, h => by
    simp only [List.getElem?_cons_succ] at h
    have := StackR_get hws h
    have hk : k < ws.length := (List.getElem?_eq_some_iff.1 h).1
    simp only [List.length_cons]
    rw [show ws.length + 1 - 1 - (k + 1) = ws.length - 1 - k by omega]
    exact this

theorem stepSim_dup (k : Std.U32) : StepSim (.dup k.val) (.Dup k) := by
  intro E EI env la s p st rq wk stack refs fields vars ents pc sp _ _ hop hwf hrel hnf
  have hcap := (hwf.effect rfl).2
  have hpcl := pc_lt_max hop
  rw [exec.exec_step, idx_some hop, bind_ok]
  simp only [Cedarx.InstrSem.exec1] at hnf ⊢
  cases hv : s.stack[k.val]? with
  | none => simp [hv] at hnf
  | some v =>
    have hk : k.val < s.stack.length := (List.getElem?_eq_some_iff.1 hv).1
    obtain ⟨⟨c0, hc0, hco⟩, hcv⟩ := StackR_get hrel.hstack hv
    have hsp := hrel.hsp
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨c, hc⟩
    have hc' : stack.val[i2.val]? = some c := by rw [hc]; exact List.getElem?_eq_getElem _
    rw [show i2.val = s.stack.length - 1 - k.val by scalar_tac, hc0] at hc'
    obtain rfl := Option.some.inj hc'
    have := push_frame (X := ok c0) (refs := refs) (fields := fields) hrel
      (by simp at hcap; omega) hpcl (by simpa using hco) hcv
    simpa using this

theorem stepSim_nip : StepSim .nip .Nip := by
  intro E EI env la s p st rq wk stack refs fields vars ents pc sp _ _ hop hwf hrel hnf
  have hpop := (hwf.effect rfl).1
  have hpcl := pc_lt_max hop
  rw [exec.exec_step, idx_some hop, bind_ok]
  obtain ⟨v, w, rest, hs⟩ := stack_cons2 s (by have := hrel.hsp; simp at hpop; omega)
  obtain ⟨hsp, -, ⟨c0, hc0, hcv⟩, hrest⟩ := hrel.top2 hs
  have hle := hrel.hle
  have hpc := hrel.hpc
  have hcan : Canonical v := by
    have := hrel.hstack; rw [hs] at this; exact this.2.1
  rw [show Cedarx.InstrSem.exec1 env s .nip =
    .next { pc := s.pc + 1, stack := v :: rest } by simp [Cedarx.InstrSem.exec1, hs]]
  step as ⟨i, hi⟩
  step as ⟨c, hc⟩
  have hc' : stack.val[i.val]? = some c := by rw [hc]; exact List.getElem?_eq_getElem _
  rw [hi, hc0] at hc'
  obtain rfl := Option.some.inj hc'
  step as ⟨i3, hi3⟩
  step as ⟨x, back, hx2, hback⟩
  subst hback
  step*
  simp only [StepR]
  refine ⟨⟨by scalar_tac, by simp only [List.length_cons]; scalar_tac, by scalar_tac, ?_⟩, grows_set⟩
  rw [alloc.vec.Vec.set_val_eq, show i3.val = rest.length by scalar_tac]
  exact StackR_push hrest (by scalar_tac) hcv hcan

/-! ### Jumps and `Ret` -/

theorem stepSim_jmp (t : Std.U32) : StepSim (.jmp t.val) (.Jmp t) := by
  intro E EI env la s p st rq wk stack refs fields vars ents pc sp _ _ hop hwf hrel hnf
  rw [exec.exec_step, idx_some hop, bind_ok]
  obtain ⟨hpc, hsp, hle, hst⟩ := hrel
  simp only [lift, bind_ok, WP.spec_ok, Cedarx.InstrSem.exec1, StepR]
  exact ⟨⟨by rw [U32.cast_Usize_val_eq], hsp, hle, hst⟩, grows_same⟩

/-- A conditional jump, given the value `b` of the condition: `jmp` iff `b = when`. -/
theorem stepSim_jmpIf (whn : Bool) (t : Std.U32) (k : Std.U64) (hk : k.val = if whn then 1 else 0)
    (i : Cedarx.Instr) (op : prog.Op)
    (habs : ∀ env s, Cedarx.InstrSem.exec1 env s i =
      Cedarx.InstrSem.jumpIf s whn t.val)
    (hstep : ∀ {E : Type} (EI : exec.Entities E) (p : prog.Program) (st rq wk) stack refs fields
      vars (ents : E) (pc sp : Std.Usize), p.ops.val[pc.val]? = some op →
      exec.exec_step EI p st rq wk stack refs fields vars ents pc sp = do
        let i ← sp - 1#usize
        let c ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice prog.Cell) stack i
        if c.tag != mem.TAG_BOOL
        then ok (exec.Next.Done (core.result.Result.Err exec.VmFailure.Fault), wk, stack, refs, fields)
        else
          if c.pay = k
          then do
            let i1 ← lift (UScalar.cast .Usize t)
            ok (exec.Next.Go i1 i, wk, stack, refs, fields)
          else do
            let i1 ← pc + 1#usize
            ok (exec.Next.Go i1 i, wk, stack, refs, fields))
    (heff : prog.effect op = ok (1#u32, 0#u32)) :
    StepSim i op := by
  intro E EI env la s p st rq wk stack refs fields vars ents pc sp _ _ hop hwf hrel hnf
  have hpop := (hwf.effect heff).1
  rw [hstep EI p st rq wk stack refs fields vars ents pc sp hop]
  have hpcl := pc_lt_max hop
  rw [habs]
  obtain ⟨v, rest, hs⟩ := stack_cons s (by have := hrel.hsp; simp at hpop; omega)
  obtain ⟨hsp, ⟨c0, hc0, hcv⟩, hrest⟩ := hrel.top hs
  have hpc := hrel.hpc
  have hle := hrel.hle
  step as ⟨i, hi⟩
  step as ⟨c, hc⟩
  have hc' : stack.val[i.val]? = some c := by rw [hc]; exact List.getElem?_eq_getElem _
  rw [hi, hc0] at hc'
  have hcc : c = c0 := (Option.some.inj hc').symm
  subst hcc

  simp only [Cedarx.InstrSem.jumpIf, hs]
  by_cases htag : c.tag = mem.TAG_BOOL
  · obtain ⟨b, rfl⟩ := (tag_bool_iff hcv.cellR).mp htag
    simp only [CellO, CellR] at hcv
    simp only [htag, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hpay : (c.pay = k) ↔ (b == whn) = true := by
      rw [UScalar.eq_equiv, hcv.2, hk]
      cases b <;> cases whn <;> simp
    by_cases hb : (b == whn) = true
    · simp only [hpay.mpr hb, ↓reduceIte, hb, lift, bind_ok, WP.spec_ok, StepR]
      exact ⟨⟨by rw [U32.cast_Usize_val_eq], by scalar_tac, by scalar_tac, hrest⟩, grows_same⟩
    · have : ¬ c.pay = k := fun e => hb (hpay.mp e)
      simp only [this, ↓reduceIte, hb, Bool.false_eq_true]
      step*
      simp only [StepR]
      exact ⟨⟨by scalar_tac, by scalar_tac, by scalar_tac, hrest⟩, grows_same⟩
  · have hnb : ∀ b, v ≠ .prim (.bool b) := fun b hv => htag ((tag_bool_iff hcv.cellR).mpr ⟨b, hv⟩)
    have : (c.tag != mem.TAG_BOOL) = true := by simp [htag]
    simp only [this, ↓reduceIte, WP.spec_ok]
    split
    · rename_i b rest' h; cases h; exact absurd rfl (hnb b)
    · exact ⟨by simp [StepR], grows_same⟩

theorem stepSim_jmpIfFalse (t : Std.U32) : StepSim (.jmpIfFalse t.val) (.JmpFalse t) := by
  exact stepSim_jmpIf false t 0#u64 (by simp) _ (.JmpFalse t) (fun _ _ => rfl)
    (fun EI p st rq wk stack refs fields vars ents pc sp hop => by
      (rw [exec.exec_step, idx_some hop, bind_ok]))
    rfl

theorem stepSim_jmpIfTrue (t : Std.U32) : StepSim (.jmpIfTrue t.val) (.JmpTrue t) := by
  exact stepSim_jmpIf true t 1#u64 (by simp) _ (.JmpTrue t) (fun _ _ => rfl)
    (fun EI p st rq wk stack refs fields vars ents pc sp hop => by
      (rw [exec.exec_step, idx_some hop, bind_ok]))
    rfl

theorem stepSim_ret : StepSim .ret .Ret := by
  intro E EI env la s p st rq wk stack refs fields vars ents pc sp _ _ hop hwf hrel hnf
  have hpop := (hwf.effect rfl).1
  rw [exec.exec_step, idx_some hop, bind_ok]
  obtain ⟨v, rest, hs⟩ := stack_cons s (by have := hrel.hsp; simp at hpop; omega)
  obtain ⟨hsp, ⟨c0, hc0, hcv⟩, hrest⟩ := hrel.top hs
  refine read1 stack sp _ c0 (by omega) hrel.hle hc0 ?_
  simp only [WP.spec_ok, Cedarx.InstrSem.exec1, hs, StepR]
  exact ⟨⟨hcv, hrel.canon1 hs⟩, grows_same⟩

/-! ### `Not` -/

theorem stepSim_not : StepSim .not .Not := by
  intro E EI env la s p st rq wk stack refs fields vars ents pc sp _ _ hop hwf hrel hnf
  have hpop := (hwf.effect rfl).1
  rw [exec.exec_step, idx_some hop, bind_ok]
  obtain ⟨v, rest, hs⟩ := stack_cons s (by have := hrel.hsp; simp at hpop; omega)
  obtain ⟨hsp, ⟨c0, hc0, hcv⟩, hrest⟩ := hrel.top hs
  have hpcl := pc_lt_max hop
  refine read1 stack sp _ c0 (by omega) hrel.hle hc0 ?_
  simp only [Cedarx.InstrSem.exec1, Cedarx.InstrSem.unary, hs]
  by_cases htag : c0.tag = mem.TAG_BOOL
  · obtain ⟨b, rfl⟩ := (tag_bool_iff hcv.cellR).mp htag
    simp only [htag, ↓reduceIte, Std.bind_assoc, bind_ok]
    refine WP.spec_bind (not_cell _ c0 b hcv.cellR) ?_
    intro c hc
    refine put1_frame (hc.toO ?_) hrest hsp hrel.hle hrel.hpc hpcl
    intro v hv
    simp only [apply₁, Except.ok.injEq] at hv
    subst hv
    exact .inl ⟨!b, by simp [Cedarx.InstrSem.erase]⟩
  · have hnb : ∀ b, v ≠ .prim (.bool b) := fun b hv => htag ((tag_bool_iff hcv.cellR).mpr ⟨b, hv⟩)
    simp only [htag, ↓reduceIte, exec.fault, bind_ok]
    rw [apply₁_not_err hnb]
    exact put1_frame (R := .error .typeError) (by simp [ResO]) hrest hsp hrel.hle hrel.hpc hpcl

/-! ### The number instructions -/

/-- The two-operand number instructions. -/
def Int2Op : prog.Op → Prop
  | .Lt | .Le | .Add | .Sub | .Mul | .DecLt | .DecLe | .DecGt | .DecGe | .DtOffset
  | .DtSince => True
  | _ => False

theorem Int2Op.cases {op : prog.Op} (h : Int2Op op) : op = .Lt ∨ op = .Le ∨ op = .Add ∨
    op = .Sub ∨ op = .Mul ∨ op = .DecLt ∨ op = .DecLe ∨ op = .DecGt ∨ op = .DecGe ∨
    op = .DtOffset ∨ op = .DtSince := by
  cases op <;> simp_all [Int2Op]

/-- The one-operand number instructions. -/
def Int1Op : prog.Op → Prop
  | .Neg | .DurMs | .DurSecs | .DurMins | .DurHours | .DurDays | .DtTime | .DtDate => True
  | _ => False

/-- How a one-operand number instruction reads its operand. -/
def fetch1 : prog.Op → prog.Cell → Std.Result (core.result.Result Std.I64 exec.Stop)
  | .Neg, c => exec.int1 c
  | .DtTime, c | .DtDate, c => exec.num1 c mem.TAG_DT
  | _, c => exec.num1 c mem.TAG_DUR

/-- `exec_step` on a two-operand number instruction. -/
def int2Step (op : prog.Op) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
    (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
    (pc sp : Std.Usize) :
    Std.Result (exec.Next × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec prog.Cell) ×
      (alloc.vec.Vec Std.U32) × (alloc.vec.Vec (Std.U32 × Std.U32))) := do
  let i ← sp - 2#usize
  let c ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice prog.Cell) stack i
  let i1 ← sp - 1#usize
  let c1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice prog.Cell) stack i1
  let r ← fetch2 op c c1
  match r with
  | core.result.Result.Ok p1 =>
    let (i2, j) := p1
    let r1 ← int2Res op i2 j
    let (n, stack1) ← exec.put2 stack sp pc r1
    ok (n, wk, stack1, refs, fields)
  | core.result.Result.Err e =>
    let (n, stack1) ← exec.put2 stack sp pc (core.result.Result.Err e)
    ok (n, wk, stack1, refs, fields)

theorem exec_step_int2 {E : Type} (EI : exec.Entities E) (p : prog.Program)
    (st rq wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
    (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
    (vars : exec.Vars) (ents : E) (pc sp : Std.Usize) (op : prog.Op)
    (hop : p.ops.val[pc.val]? = some op) (hk : Int2Op op) :
    exec.exec_step EI p st rq wk stack refs fields vars ents pc sp =
      int2Step op wk stack refs fields pc sp := by
  have hidx := idx_some hop
  cases op <;> simp only [Int2Op] at hk <;>
    (simp only [exec.exec_step, hidx, bind_ok, int2Step,
      int2Res, fetch2, Std.bind_assoc]; rfl)

/-- `exec_step` on a one-operand number instruction. -/
def int1Step (op : prog.Op) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
    (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
    (pc sp : Std.Usize) :
    Std.Result (exec.Next × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec prog.Cell) ×
      (alloc.vec.Vec Std.U32) × (alloc.vec.Vec (Std.U32 × Std.U32))) := do
  let i ← sp - 1#usize
  let c ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice prog.Cell) stack i
  let r ← fetch1 op c
  match r with
  | core.result.Result.Ok v =>
    let r1 ← int1Res op v
    let (n, stack1) ← exec.put1 stack sp pc r1
    ok (n, wk, stack1, refs, fields)
  | core.result.Result.Err e =>
    let (n, stack1) ← exec.put1 stack sp pc (core.result.Result.Err e)
    ok (n, wk, stack1, refs, fields)

theorem exec_step_int1 {E : Type} (EI : exec.Entities E) (p : prog.Program)
    (st rq wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
    (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
    (vars : exec.Vars) (ents : E) (pc sp : Std.Usize) (op : prog.Op)
    (hop : p.ops.val[pc.val]? = some op) (hk : Int1Op op) :
    exec.exec_step EI p st rq wk stack refs fields vars ents pc sp =
      int1Step op wk stack refs fields pc sp := by
  have hidx := idx_some hop
  cases op <;> simp only [Int1Op] at hk <;>
    (simp only [exec.exec_step, hidx, bind_ok, int1Step,
      int1Res, fetch1, Std.bind_assoc]; rfl)

theorem fetch1_spec {m : Mem} {v : Value} {c : prog.Cell} (h : CellR m v c) (op : prog.Op)
    (hop : Int1Op op) :
    fetch1 op c ⦃ r => (v = numVal (tag1 op) (toI64 (UScalar.hcast .I64 c.pay)) ∧
        r = .Ok (UScalar.hcast .I64 c.pay)) ∨
      (r = .Err (.Vm .Fault) ∧ ¬ ∃ a, v = numVal (tag1 op) a) ⦄ := by
  cases op <;> simp only [Int1Op] at hop
  case Neg =>
    have := num1_spec h mem.TAG_INT (by rw [toU8_TAG_INT]; decide)
    rw [toU8_TAG_INT] at this; exact this
  case DtTime | DtDate =>
    have := num1_spec h mem.TAG_DT (by rw [toU8_TAG_DT]; decide)
    rw [toU8_TAG_DT] at this; exact this
  all_goals
    have := num1_spec h mem.TAG_DUR (by rw [toU8_TAG_DUR]; decide)
    rw [toU8_TAG_DUR] at this; exact this

/-- The results of the two-operand number instructions are booleans or numbers. -/
theorem int2Sem_scalar (es : Entities) (op : prog.Op) (t1 t2 : UInt8) (ht : Tags2 op t1 t2)
    (a b : Int64) :
    ∀ v, int2Sem es op t1 t2 a b = .ok v → IsScalar (Cedarx.InstrSem.erase v) := by
  intro v h
  cases op <;> simp only [Tags2] at ht
  all_goals try (obtain ⟨rfl, rfl⟩ := ht)
  all_goals try (obtain ⟨rfl, ht⟩ := ht; rcases ht with rfl | rfl | rfl)
  all_goals (simp [int2Sem, apply₂, intOrErr, Cedarx.InstrSem.extCall, Cedarx.ExtOp.fn, call, res,
    Ext.Datetime.offset, Ext.Datetime.durationSince] at h)
  all_goals (try split at h)
  all_goals (try simp at h)
  all_goals (try subst h)
  all_goals (simp [Cedarx.InstrSem.erase, IsScalar, numOf])

/-- The results of the one-operand number instructions are numbers. -/
theorem int1Sem_scalar (op : prog.Op) (a : Int64) :
    ∀ v, int1Sem op a = .ok v → IsScalar (Cedarx.InstrSem.erase v) := by
  intro v h
  cases op <;> simp [int1Sem, tag1, apply₁, intOrErr, Cedarx.InstrSem.extCall, Cedarx.ExtOp.fn,
    call, res] at h <;>
    (try split at h) <;> (try simp at h) <;> (try subst h) <;>
    simp [Cedarx.InstrSem.erase, IsScalar, numOf]

/-- The simulation of a two-operand number instruction, given what the abstract instruction
    does on numbers of the tags it takes and on other operands. -/
theorem stepSim_int2 (i : Cedarx.Instr) (op : prog.Op) (hop : Int2Op op)
    (habs_int : ∀ env (s : Cedarx.InstrSem.State) t1 t2 a b rest, Tags2 op t1 t2 →
      s.stack = numVal t2 b :: numVal t1 a :: rest →
      Cedarx.InstrSem.exec1 env s i =
        Cedarx.InstrSem.finish s rest (int2Sem env.es op t1 t2 a b))
    (habs_err : ∀ env (s : Cedarx.InstrSem.State) v1 v2 rest,
      s.stack = v2 :: v1 :: rest →
      (¬ ∃ t1 t2 a b, Tags2 op t1 t2 ∧ v1 = numVal t1 a ∧ v2 = numVal t2 b) →
      Cedarx.InstrSem.exec1 env s i = .halt .fault) :
    StepSim i op := by
  intro E EI env la s p st rq wk stack refs fields vars ents pc sp _ _ hop' hwf hrel hnf
  have hpop : 2 ≤ sp.val := by
    obtain ⟨pop, push, heff, hpop, _⟩ := hwf
    cases op <;> simp only [Int2Op] at hop <;>
    (simp only [prog.effect, ok.injEq, Prod.mk.injEq] at heff; obtain ⟨rfl, rfl⟩ := heff
     simp at hpop; omega)
  rw [exec_step_int2 EI p st rq wk stack refs fields vars ents pc sp op hop' hop]
  unfold int2Step
  obtain ⟨v2, v1, rest, hs⟩ := stack_cons2 s (by have := hrel.hsp; omega)
  obtain ⟨hsp, ⟨c1, e1, h1⟩, ⟨c2, e2, h2⟩, hrest⟩ := hrel.top2 hs
  have hpcl := pc_lt_max hop'
  refine read2 stack sp _ c1 c2 hpop hrel.hle e1 e2 ?_
  refine WP.spec_bind (fetch2_spec h1.cellR h2.cellR op hop.cases) ?_
  rintro r (⟨t1, t2, ht, rfl, rfl, rfl⟩ | ⟨rfl, hn⟩)
  · simp only
    refine WP.spec_bind (int2Res_corr (Mem.ofVecs st rq p.lits wk) env.es op t1 t2 ht _ _) ?_
    intro r1 hr1
    rw [habs_int env s t1 t2 _ _ rest ht hs]
    exact put2_frame (hr1.toO (int2Sem_scalar env.es op t1 t2 ht _ _)) hrest hsp hrel.hle
      hrel.hpc hpcl
  · simp only
    rw [habs_err env s v1 v2 rest hs hn]
    exact put2_frame (R := .error .typeError) (by simp [ResO]) hrest hsp hrel.hle hrel.hpc hpcl

/-- The simulation of a one-operand number instruction, given what the abstract instruction
    does on a number of the tag it takes and on another operand. -/
theorem stepSim_int1 (i : Cedarx.Instr) (op : prog.Op) (hop : Int1Op op)
    (habs_int : ∀ env (s : Cedarx.InstrSem.State) a rest,
      s.stack = numVal (tag1 op) a :: rest →
      Cedarx.InstrSem.exec1 env s i =
        Cedarx.InstrSem.finish s rest (int1Sem op a))
    (habs_err : ∀ env (s : Cedarx.InstrSem.State) v rest,
      s.stack = v :: rest → (¬ ∃ a, v = numVal (tag1 op) a) →
      Cedarx.InstrSem.exec1 env s i = .halt .fault) :
    StepSim i op := by
  intro E EI env la s p st rq wk stack refs fields vars ents pc sp _ _ hop' hwf hrel hnf
  have hpop : 1 ≤ sp.val := by
    obtain ⟨pop, push, heff, hpop, _⟩ := hwf
    cases op <;> simp only [Int1Op] at hop <;>
    (simp only [prog.effect, ok.injEq, Prod.mk.injEq] at heff; obtain ⟨rfl, rfl⟩ := heff
     simp at hpop; omega)
  rw [exec_step_int1 EI p st rq wk stack refs fields vars ents pc sp op hop' hop]
  unfold int1Step
  obtain ⟨v, rest, hs⟩ := stack_cons s (by have := hrel.hsp; omega)
  obtain ⟨hsp, ⟨c0, hc0, hcv⟩, hrest⟩ := hrel.top hs
  have hpcl := pc_lt_max hop'
  refine read1 stack sp _ c0 hpop hrel.hle hc0 ?_
  refine WP.spec_bind (fetch1_spec hcv.cellR op hop) ?_
  rintro r (⟨rfl, rfl⟩ | ⟨rfl, hn⟩)
  · simp only
    refine WP.spec_bind (int1Res_corr (Mem.ofVecs st rq p.lits wk) op _) ?_
    intro r1 hr1
    rw [habs_int env s _ rest hs]
    exact put1_frame (hr1.toO (int1Sem_scalar op _)) hrest hsp hrel.hle hrel.hpc hpcl
  · simp only
    rw [habs_err env s v rest hs hn]
    exact put1_frame (R := .error .typeError) (by simp [ResO]) hrest hsp hrel.hle hrel.hpc hpcl

theorem finish_eq_fault {s : Cedarx.InstrSem.State} {rest : List Value}
    {R : Cedar.Spec.Result Value} (h : R = .error .typeError) :
    Cedarx.InstrSem.finish s rest R = .halt .fault := by
  subst h; rfl

set_option hygiene false in
/-- Solve the `habs_err` obligation of a two-operand instruction: unfold Cedar's operation, and
    in each case where it succeeds give the tags of the operands. -/
local macro "abs_err2" : tactic => `(tactic| (
  intro env s v1 v2 rest hs hn
  simp only [Cedarx.InstrSem.exec1, Cedarx.InstrSem.binary, Cedarx.InstrSem.popN,
    Cedarx.InstrSem.extArity, hs, List.length_cons, Nat.le_add_left, ↓reduceIte, List.take,
    List.drop, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    Cedarx.InstrSem.extCall, Cedarx.ExtOp.fn]
  apply finish_eq_fault
  first | unfold apply₂ | unfold call
  split
  all_goals try (rename_i hl; simp only [List.cons.injEq, and_true] at hl; obtain ⟨rfl, rfl⟩ := hl)
  all_goals first
    | rfl
    | contradiction
    | (exfalso; apply hn; first
        | exact ⟨TAG_INT, TAG_INT, _, _, ⟨rfl, .inl rfl⟩, (numVal_int _).symm, (numVal_int _).symm⟩
        | exact ⟨TAG_DT, TAG_DT, _, _, ⟨rfl, .inr (.inl rfl)⟩, (numVal_dt _).symm, (numVal_dt _).symm⟩
        | exact ⟨TAG_DUR, TAG_DUR, _, _, ⟨rfl, .inr (.inr rfl)⟩, (numVal_dur _).symm,
            (numVal_dur _).symm⟩
        | exact ⟨TAG_INT, TAG_INT, _, _, ⟨rfl, rfl⟩, (numVal_int _).symm, (numVal_int _).symm⟩
        | exact ⟨TAG_DEC, TAG_DEC, _, _, ⟨rfl, rfl⟩, (numVal_dec _).symm, (numVal_dec _).symm⟩
        | exact ⟨TAG_DT, TAG_DUR, _, _, ⟨rfl, rfl⟩, (numVal_dt _).symm, (numVal_dur _).symm⟩
        | exact ⟨TAG_DT, TAG_DT, _, _, ⟨rfl, rfl⟩, (numVal_dt _).symm, (numVal_dt _).symm⟩)
    | trace_state))

set_option hygiene false in
/-- Solve the `habs_int` obligation of a two-operand instruction. -/
local macro "abs_int2" : tactic => `(tactic| (
  intro env s t1 t2 a b rest ht hs
  simp only [Cedarx.InstrSem.exec1, Cedarx.InstrSem.binary, Cedarx.InstrSem.popN,
    Cedarx.InstrSem.extArity, hs, int2Sem]
  try simp [List.take, List.drop]))

theorem stepSim_less : StepSim .less .Lt := by
  apply stepSim_int2 .less .Lt trivial
  · abs_int2
  · abs_err2

theorem stepSim_lessEq : StepSim .lessEq .Le := by
  apply stepSim_int2 .lessEq .Le trivial
  · abs_int2
  · abs_err2

/-- `less` on operands that are not two numbers of one of its tags faults. -/
theorem less_fault : ∀ env (s : Cedarx.InstrSem.State) v1 v2 rest,
    s.stack = v2 :: v1 :: rest →
    (¬ ∃ t1 t2 a b, Tags2 .Lt t1 t2 ∧ v1 = numVal t1 a ∧ v2 = numVal t2 b) →
    Cedarx.InstrSem.exec1 env s .less = .halt .fault := by
  abs_err2

/-- `lessEq` on operands that are not two numbers of one of its tags faults. -/
theorem lessEq_fault : ∀ env (s : Cedarx.InstrSem.State) v1 v2 rest,
    s.stack = v2 :: v1 :: rest →
    (¬ ∃ t1 t2 a b, Tags2 .Le t1 t2 ∧ v1 = numVal t1 a ∧ v2 = numVal t2 b) →
    Cedarx.InstrSem.exec1 env s .lessEq = .halt .fault := by
  abs_err2

theorem stepSim_add : StepSim .add .Add := by
  apply stepSim_int2 .add .Add trivial
  · abs_int2
  · abs_err2

theorem stepSim_sub : StepSim .sub .Sub := by
  apply stepSim_int2 .sub .Sub trivial
  · abs_int2
  · abs_err2

theorem stepSim_mul : StepSim .mul .Mul := by
  apply stepSim_int2 .mul .Mul trivial
  · abs_int2
  · abs_err2

theorem stepSim_decimalLt : StepSim (.ext .decimalLt) .DecLt := by
  apply stepSim_int2 (.ext .decimalLt) .DecLt trivial
  · abs_int2
  · abs_err2

theorem stepSim_decimalLe : StepSim (.ext .decimalLe) .DecLe := by
  apply stepSim_int2 (.ext .decimalLe) .DecLe trivial
  · abs_int2
  · abs_err2

theorem stepSim_decimalGt : StepSim (.ext .decimalGt) .DecGt := by
  apply stepSim_int2 (.ext .decimalGt) .DecGt trivial
  · abs_int2
  · abs_err2

theorem stepSim_decimalGe : StepSim (.ext .decimalGe) .DecGe := by
  apply stepSim_int2 (.ext .decimalGe) .DecGe trivial
  · abs_int2
  · abs_err2

theorem stepSim_offset : StepSim (.ext .offset) .DtOffset := by
  apply stepSim_int2 (.ext .offset) .DtOffset trivial
  · abs_int2
  · abs_err2

theorem stepSim_durationSince : StepSim (.ext .durationSince) .DtSince := by
  apply stepSim_int2 (.ext .durationSince) .DtSince trivial
  · abs_int2
  · abs_err2

set_option hygiene false in
/-- Solve both obligations of a one-operand instruction. -/
local macro "abs1" : tactic => `(tactic| (
  · intro env s a rest hs
    simp [Cedarx.InstrSem.exec1, Cedarx.InstrSem.unary, Cedarx.InstrSem.popN,
      Cedarx.InstrSem.extArity, hs, int1Sem, tag1]
  · intro env s v rest hs hn
    simp only [Cedarx.InstrSem.exec1, Cedarx.InstrSem.unary, Cedarx.InstrSem.popN,
      Cedarx.InstrSem.extArity, hs, List.length_cons, Nat.le_add_left, ↓reduceIte, List.take,
      List.drop, List.reverse_cons, List.reverse_nil, List.nil_append,
      Cedarx.InstrSem.extCall, Cedarx.ExtOp.fn]
    apply finish_eq_fault
    first | unfold apply₁ | unfold call
    split
    all_goals try (rename_i hl; simp only [List.cons.injEq, and_true] at hl; subst hl)
    all_goals first
      | rfl
      | contradiction
      | (exfalso; apply hn; first
          | exact ⟨_, (numVal_int _).symm⟩
          | exact ⟨_, (numVal_dt _).symm⟩
          | exact ⟨_, (numVal_dur _).symm⟩)
      | trace_state))

theorem stepSim_neg : StepSim .neg .Neg := by
  apply stepSim_int1 .neg .Neg trivial
  abs1

theorem stepSim_toMilliseconds : StepSim (.ext .toMilliseconds) .DurMs := by
  apply stepSim_int1 (.ext .toMilliseconds) .DurMs trivial
  abs1

theorem stepSim_toSeconds : StepSim (.ext .toSeconds) .DurSecs := by
  apply stepSim_int1 (.ext .toSeconds) .DurSecs trivial
  abs1

theorem stepSim_toMinutes : StepSim (.ext .toMinutes) .DurMins := by
  apply stepSim_int1 (.ext .toMinutes) .DurMins trivial
  abs1

theorem stepSim_toHours : StepSim (.ext .toHours) .DurHours := by
  apply stepSim_int1 (.ext .toHours) .DurHours trivial
  abs1

theorem stepSim_toDays : StepSim (.ext .toDays) .DurDays := by
  apply stepSim_int1 (.ext .toDays) .DurDays trivial
  abs1

theorem stepSim_toTime : StepSim (.ext .toTime) .DtTime := by
  apply stepSim_int1 (.ext .toTime) .DtTime trivial
  abs1

theorem stepSim_toDate : StepSim (.ext .toDate) .DtDate := by
  apply stepSim_int1 (.ext .toDate) .DtDate trivial
  abs1

/-! ### Equality and set membership -/

/-- `bool_res` turns a `BoolR`-related result into a `ResO`-related one. -/
theorem bool_res_corr (m : Mem) {R : Cedar.Spec.Result Value}
    {r : core.result.Result Bool exec.Stop} (h : BoolR R r) :
    exec.bool_res r ⦃ r1 => ResO m R r1 ⦄ := by
  unfold exec.bool_res
  rcases r with b | st
  · rcases R with e | v
    · cases e <;> simp [BoolR] at h
    · simp only [BoolR] at h; subst h
      refine WP.spec_bind (cbool_ocorr m b b rfl) ?_
      intro c hc
      simp only [WP.spec_ok, ResO, erase_prim]
      exact ⟨hc, canonical_prim _⟩
  · simp only [WP.spec_ok]
    rcases R with e | v
    · cases e <;> rcases st with e' | f <;> (try cases f) <;> simp_all [BoolR, ResO]
    · simp [BoolR] at h

theorem stepSim_eq (hplat : System.Platform.numBits = 64) : StepSim .eq .Eq := by
  intro E EI env la s p st rq wk stack refs fields vars ents pc sp _ _ hop hwf hrel hnf
  have hpop := (hwf.effect rfl).1
  rw [exec.exec_step, idx_some hop, bind_ok]
  obtain ⟨v2, v1, rest, hs⟩ := stack_cons2 s (by have := hrel.hsp; simp at hpop; omega)
  obtain ⟨hsp, ⟨c1, e1, h1⟩, ⟨c2, e2, h2⟩, hrest⟩ := hrel.top2 hs
  obtain ⟨k1, k2⟩ := hrel.canon2 hs
  refine read2 stack sp _ c1 c2 (by omega) hrel.hle e1 e2 ?_
  refine WP.spec_bind (cell_eq_corr st rq p.lits wk hplat k1 k2 h1 h2) ?_
  intro b hb
  refine WP.spec_bind (cbool_ocorr (Mem.ofVecs st rq p.lits wk) b (v1 == v2) ?_) ?_
  · rw [Bool.eq_iff_iff, hb]; simp
  intro c hc
  simp only [Cedarx.InstrSem.exec1, Cedarx.InstrSem.binary, hs,
    apply₂]
  exact put2_frame (R := .ok (.prim (.bool (v1 == v2))))
    ⟨by simpa [erase_prim] using hc, by simp [erase_prim, canonical_prim]⟩
    hrest hsp hrel.hle hrel.hpc (pc_lt_max hop)

/-- The simulation of a two-operand instruction that computes a boolean with `F` and stores
    it with `bool_res`, given that `F` computes Cedar's `bop` on canonical operands. -/
theorem stepSim_bool2 (i : Cedarx.Instr) (op : prog.Op) (bop : BinaryOp)
    (F : alloc.vec.Vec Std.U8 → alloc.vec.Vec Std.U8 → alloc.vec.Vec Std.U8 →
      alloc.vec.Vec Std.U8 → prog.Cell → prog.Cell → Std.Result (core.result.Result Bool exec.Stop))
    (hstep : ∀ {E : Type} (EI : exec.Entities E) (p : prog.Program) (st rq wk) stack refs fields
      vars (ents : E) (pc sp : Std.Usize), p.ops.val[pc.val]? = some op →
      exec.exec_step EI p st rq wk stack refs fields vars ents pc sp = do
        let i ← sp - 2#usize
        let c ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice prog.Cell) stack i
        let i1 ← sp - 1#usize
        let c1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice prog.Cell) stack i1
        let r ← F st rq p.lits wk c c1
        let r1 ← exec.bool_res r
        let (n, stack1) ← exec.put2 stack sp pc r1
        ok (n, wk, stack1, refs, fields))
    (heff : prog.effect op = ok (2#u32, 1#u32))
    (habs : ∀ env s, Cedarx.InstrSem.exec1 env s i =
      Cedarx.InstrSem.binary env s bop)
    (hF : ∀ (st rq li wk : alloc.vec.Vec Std.U8) (es : Entities) (v1 v2 : Value)
      (c1 c2 : prog.Cell), Canonical v1 → Canonical v2 →
      CellO (Mem.ofVecs st rq li wk) v1 c1 → CellO (Mem.ofVecs st rq li wk) v2 c2 →
      F st rq li wk c1 c2 ⦃ r => BoolR (apply₂ bop v1 v2 es) r ⦄) :
    StepSim i op := by
  intro E EI env la s p st rq wk stack refs fields vars ents pc sp _ _ hop hwf hrel hnf
  have hpop := (hwf.effect heff).1
  rw [hstep EI p st rq wk stack refs fields vars ents pc sp hop]
  obtain ⟨v2, v1, rest, hs⟩ := stack_cons2 s (by have := hrel.hsp; simp at hpop; omega)
  obtain ⟨hsp, ⟨c1, e1, h1⟩, ⟨c2, e2, h2⟩, hrest⟩ := hrel.top2 hs
  obtain ⟨k1, k2⟩ := hrel.canon2 hs
  refine read2 stack sp _ c1 c2 (by omega) hrel.hle e1 e2 ?_
  refine WP.spec_bind (hF st rq p.lits wk env.es v1 v2 c1 c2 k1 k2 h1 h2) ?_
  intro r hr
  refine WP.spec_bind (bool_res_corr (Mem.ofVecs st rq p.lits wk) hr) ?_
  intro r1 hr1
  rw [habs]
  simp only [Cedarx.InstrSem.binary, hs]
  exact put2_frame hr1 hrest hsp hrel.hle hrel.hpc (pc_lt_max hop)

theorem stepSim_contains (hplat : System.Platform.numBits = 64) :
    StepSim .contains .Contains :=
  stepSim_bool2 .contains .Contains .contains exec.op_contains
    (fun EI p st rq wk stack refs fields vars ents pc sp hop => by
      (rw [exec.exec_step, idx_some hop, bind_ok]))
    rfl (fun _ _ => rfl)
    (fun st rq li wk es v1 v2 c1 c2 k1 k2 h1 h2 =>
      op_contains_corr st rq li wk hplat es k1 k2 h1 h2)

theorem stepSim_containsAll (hplat : System.Platform.numBits = 64) :
    StepSim .containsAll .ContainsAll :=
  stepSim_bool2 .containsAll .ContainsAll .containsAll
    (fun st rq li wk c1 c2 => exec.op_contains_set st rq li wk c1 c2 true)
    (fun EI p st rq wk stack refs fields vars ents pc sp hop => by
      (rw [exec.exec_step, idx_some hop, bind_ok]))
    rfl (fun _ _ => rfl)
    (fun st rq li wk es v1 v2 c1 c2 k1 k2 h1 h2 =>
      op_contains_set_corr st rq li wk hplat true es k1 k2 h1 h2)

theorem stepSim_containsAny (hplat : System.Platform.numBits = 64) :
    StepSim .containsAny .ContainsAny :=
  stepSim_bool2 .containsAny .ContainsAny .containsAny
    (fun st rq li wk c1 c2 => exec.op_contains_set st rq li wk c1 c2 false)
    (fun EI p st rq wk stack refs fields vars ents pc sp hop => by
      (rw [exec.exec_step, idx_some hop, bind_ok]))
    rfl (fun _ _ => rfl)
    (fun st rq li wk es v1 v2 c1 c2 k1 k2 h1 h2 =>
      op_contains_set_corr st rq li wk hplat false es k1 k2 h1 h2)

end CedarxProofs
