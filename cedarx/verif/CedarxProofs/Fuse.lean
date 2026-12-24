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

import CedarxProofs.Final

/-!
# Superinstructions

`prog::fuse` (`kernel/src/prog.rs`) writes a superinstruction over the first of two instructions of
a decoded program: `ldvar_ v; getatr a g` becomes `VarAttr v a g t`, `pshref tag a; eqcell` becomes
`EqLit tag a t`, and `pshint k; lssint` (`leqint`) becomes `LtInt k t` (`LeInt k t`), and
`pshbol b; setres k` becomes `SetResLit k b t`, where `t` is the position after the second
instruction. `pshbol b; jmpfal t1` (`jmptru t1`) becomes a `Jmp` to where the pair goes: `t1` or
`t`. The second instruction stays where it is, since a jump may reach it. The compiler does not emit
superinstructions and the compiled policy set has no opcode for them, so the interface between
`cedarc` and the VM does not change.

* `FusedRel li la pc i1 i2 op`: the superinstruction `op` at `pc` stands for the abstract
  instructions `i1` at `pc` and `i2` at `pc + 1`, and continues at its jump target
  (`Heights.succN`): `pc + 2`, or the target of the jump of `i2`.
* `FProgSim c p la`: `ProgSim` where an instruction may also be a superinstruction of the two
  abstract instructions at its position (`ProgSim.toF`).
* `fused_sim`: one `exec_step` on a superinstruction does what the abstract machine does in
  two steps. The first instruction of each pair pushes a value and cannot fail, so the
  obligation is stated from the state after it, `s1`: the Rust step relates (`StepR`) to the
  abstract step of `i2` at `s1`. `SetResLit`, whose second instruction belongs to the program
  machine, is `ProgRun.prog_step_setResLit`.
* `fuse_spec`, `fuse_program_spec`: what `fuse` returns, and that `fuse_program` gives
  `FProgSim` and `WfP` from `ProgSim`.
* `LoadProg p q`: `q` is `p` (`PolicySet::from_bytes`) or `fuse_program p`
  (`PolicySet::from_bytes_with`); `loadProg_correct` gives `FProgSim` and `WfP` for
  both, which is what `EndToEnd.end_to_end` uses.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec

namespace CedarxProofs

open Cedarx.Simulate (erase_prim)

/-- The superinstruction `op` at `pc` stands for `i1` at `pc` and `i2` at `pc + 1`, and
    continues at `pc + 2` or, for a jump, where `i2` jumps to. The fields are the side
    conditions of the simulation: the bytes of the attribute name and the address of the
    literal, as in `OpRel`. -/
inductive FusedRel (li : alloc.vec.Vec Std.U8) (la : Array UInt32) (pc : Nat) :
    Instr → Instr → prog.Op → Prop
  | varAttr (v : prog.Var) (a : Attr) (h : Cedarx.AttrHint) (bs : alloc.vec.Vec Std.U8)
      (g t : Std.U32) : bs.val.map toU8 = utf8 a → t.val = pc + 2 →
      FusedRel li la pc (.loadVar (toVar v)) (.getAttr a h) (.VarAttr v bs g t)
  | eqStr (l : Nat) (a t : Std.U32) : la[l]? = some (toU32 a) → t.val = pc + 2 →
      FusedRel li la pc (.pushStr l) .eq (.EqLit mem.TAG_STR a t)
  | eqUid (l : Nat) (a t : Std.U32) : la[l]? = some (toU32 a) → t.val = pc + 2 →
      FusedRel li la pc (.pushUid l) .eq (.EqLit mem.TAG_UID a t)
  | eqIp (l : Nat) (a t : Std.U32) : la[l]? = some (toU32 a) → t.val = pc + 2 →
      FusedRel li la pc (.pushIp l) .eq (.EqLit mem.TAG_IP a t)
  | ltInt (k : Std.I64) (t : Std.U32) : t.val = pc + 2 →
      FusedRel li la pc (.pushInt (toI64 k)) .less (.LtInt k t)
  | leInt (k : Std.I64) (t : Std.U32) : t.val = pc + 2 →
      FusedRel li la pc (.pushInt (toI64 k)) .lessEq (.LeInt k t)
  | setResLit (k : Std.U32) (b : Bool) (t : Std.U32) : t.val = pc + 2 →
      FusedRel li la pc (.pushBool b) (.setRes k.val) (.SetResLit k b t)
  | jmpFalse (b : Bool) (t1 d : Std.U32) : d.val = (if b then pc + 2 else t1.val) →
      FusedRel li la pc (.pushBool b) (.jmpIfFalse t1.val) (.Jmp d)
  | jmpTrue (b : Bool) (t1 d : Std.U32) : d.val = (if b then t1.val else pc + 2) →
      FusedRel li la pc (.pushBool b) (.jmpIfTrue t1.val) (.Jmp d)

/-- `VarEqLit v tag a t` at `pc` stands for `ldvar_ v` at `pc` and the two abstract instructions
    `i2; i3` that `EqLit tag a t` stands for at `pc + 1` (`prog::fuse_var_eq`). -/
def Fused3Rel (li : alloc.vec.Vec Std.U8) (la : Array UInt32) (pc : Nat) (i1 i2 i3 : Instr)
    (op : prog.Op) : Prop :=
  ∃ v tag a t, i1 = .loadVar (toVar v) ∧ op = .VarEqLit v tag a t ∧
    FusedRel li la (pc + 1) i2 i3 (.EqLit tag a t)

/-- `ProgSim`, where an instruction of `p` may also be a superinstruction for the two or three
    abstract instructions at its position. -/
structure FProgSim (c : Compiled) (p : prog.Program) (la : Array UInt32) : Prop where
  size : c.instrs.size = p.ops.length
  ops : ∀ (pc : Nat) (i : Instr) (op : prog.Op), c.instrs[pc]? = some i → p.ops.val[pc]? = some op →
    OpRel p.lits la i op ∨ (∃ i2, c.instrs[pc + 1]? = some i2 ∧ FusedRel p.lits la pc i i2 op) ∨
      ∃ i2 i3, c.instrs[pc + 1]? = some i2 ∧ c.instrs[pc + 2]? = some i3 ∧
        Fused3Rel p.lits la pc i i2 i3 op

theorem ProgSim.toF {c : Compiled} {p : prog.Program} {la : Array UInt32} (h : ProgSim c p la) :
    FProgSim c p la :=
  ⟨h.size, fun pc i op hi hop => .inl (h.ops pc i op hi hop)⟩

/-- A superinstruction has a jump target, where it continues. -/
theorem FusedRel.jumps {li : alloc.vec.Vec Std.U8} {la : Array UInt32} {pc : Nat}
    {i1 i2 : Instr} {op : prog.Op} (h : FusedRel li la pc i1 i2 op) : (Heights.succN op).1 = true ∧
      (Heights.succN op).2.2 = false := by
  cases h <;> simp [Heights.succN]

/-! ### One step of a superinstruction -/

/-- Reading the top cell, when the rest of the step also uses its index. -/
theorem read1i {α : Type} {P : α → Prop} (stack : alloc.vec.Vec prog.Cell) (sp : Std.Usize)
    (K : Std.Usize → prog.Cell → Std.Result α) (c0 : prog.Cell) (h1 : 1 ≤ sp.val)
    (hle : sp.val ≤ stack.length) (h : stack.val[sp.val - 1]? = some c0)
    (hk : ∀ i : Std.Usize, i.val = sp.val - 1 → K i c0 ⦃ P ⦄) :
    (do
      let i ← sp - 1#usize
      let c ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice prog.Cell) stack i
      K i c) ⦃ P ⦄ := by
  step as ⟨i, hi⟩
  step as ⟨c, hc⟩
  have hc' : stack.val[i.val]? = some c := by rw [hc]; exact List.getElem?_eq_getElem _
  rw [hi, h] at hc'
  obtain rfl := Option.some.inj hc'
  exact hk i hi

/-- Writing the result `r` of a superinstruction at `base` and continuing at `t`. -/
theorem put_to_frame {st rq li wk : alloc.vec.Vec Std.U8} {stack : alloc.vec.Vec prog.Cell}
    {refs : alloc.vec.Vec Std.U32} {fields : alloc.vec.Vec (Std.U32 × Std.U32)}
    {s : Cedarx.InstrSem.State} {rest : List Value} {R : Cedar.Spec.Result Value}
    {r : core.result.Result prog.Cell exec.Stop} {base : Std.Usize} {t : Std.U32}
    (hres : ResO (Mem.ofVecs st rq li wk) R r)
    (hrest : StackR (Mem.ofVecs st rq li wk) stack.val rest) (hb : base.val = rest.length)
    (hbl : base.val < stack.length) (ht : t.val = s.pc + 1) :
    (do
      let (n, stack1) ← exec.put_to stack base t r
      ok (n, wk, stack1, refs, fields)) ⦃ out =>
      StepR st rq li (Cedarx.InstrSem.finish s rest R) out ∧
        Grows wk stack out ⦄ := by
  unfold exec.put_to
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

/-- The cell of a request variable holds its value. -/
theorem var_cell_spec {E : Type} {m : Mem} {env : InstrSem.Env} {la : Array UInt32}
    {EI : exec.Entities E} {vars : exec.Vars} {ents : E} (henv : EnvR m env la EI vars ents)
    (v : prog.Var) :
    exec.var_cell vars v ⦃ c => CellO m (InstrSem.varValue env.req (toVar v)) c ⦄ := by
  have huid : ∀ (u : EntityUID) (x : Std.U32), OCorr m (.prim (.entityUID u)) (toU32 x) →
      exec.cref mem.TAG_UID x ⦃ c => CellO m (.prim (.entityUID u)) c ⦄ :=
    fun u x h => cref_ocorr _ _ x _ (by simp [valTag, mem.TAG_UID]; rfl)
      (by simp only [valTag]; decide) (by simp only [valTag]; decide) h
  cases v <;> simp only [exec.var_cell, toVar, InstrSem.varValue]
  · exact huid _ _ henv.principal
  · exact huid _ _ henv.action
  · exact huid _ _ henv.resource
  · have ht := valTag_erase_record env.req.context
    exact cref_ocorr _ _ _ _ (by rw [ht]; simp [mem.TAG_REC]; rfl) (by rw [ht]; decide)
      (by rw [ht]; decide) henv.context

theorem varValue_canonical {E : Type} {m : Mem} {env : InstrSem.Env} {la : Array UInt32}
    {EI : exec.Entities E} {vars : exec.Vars} {ents : E} (henv : EnvR m env la EI vars ents)
    (v : prog.Var) : Canonical (InstrSem.varValue env.req (toVar v)) := by
  cases v <;> simp only [toVar, InstrSem.varValue]
  all_goals first | exact canonical_prim _ | exact henv.ctxCanon

/-- The hypotheses of the simulation of a superinstruction at `pc`, from the state `s` before
    it (as in `StepSimS`). -/
structure FusedHyp {E : Type} (EI : exec.Entities E) (env : InstrSem.Env) (la : Array UInt32)
    (s : InstrSem.State) (p : prog.Program) (st rq wk : alloc.vec.Vec Std.U8)
    (stack : alloc.vec.Vec prog.Cell) (vars : exec.Vars) (ents : E) (pc sp : Std.Usize)
    (op : prog.Op) : Prop where
  store : StoreR (Mem.ofVecs st rq p.lits wk) EI ents env.es
  envR : EnvR (Mem.ofVecs st rq p.lits wk) env la EI vars ents
  hop : p.ops.val[pc.val]? = some op
  wf : WfAt op sp stack
  rel : RRel (Mem.ofVecs st rq p.lits wk) s stack pc sp

theorem fusedSim_varAttr (hplat : System.Platform.numBits = 64) (v : prog.Var) (a : Attr)
    (h : Cedarx.AttrHint) (bs : alloc.vec.Vec Std.U8) (g t : Std.U32)
    (hbs : bs.val.map toU8 = utf8 a)
    {E : Type} {EI : exec.Entities E} {env : InstrSem.Env} {la : Array UInt32}
    {s : InstrSem.State} {p : prog.Program} {st rq wk : alloc.vec.Vec Std.U8}
    {stack : alloc.vec.Vec prog.Cell} {refs : alloc.vec.Vec Std.U32}
    {fields : alloc.vec.Vec (Std.U32 × Std.U32)} {vars : exec.Vars} {ents : E} {pc sp : Std.Usize}
    (ht : t.val = s.pc + 2)
    (H : FusedHyp EI env la s p st rq wk stack vars ents pc sp (.VarAttr v bs g t))
    (s1 : InstrSem.State) (h1 : InstrSem.exec1 env s (.loadVar (toVar v)) = .next s1)
    (hnf : InstrSem.exec1 env s1 (.getAttr a h) ≠ .halt .fault) :
    exec.exec_step EI p st rq wk stack refs fields vars ents pc sp ⦃ r =>
      StepR st rq p.lits (InstrSem.exec1 env s1 (.getAttr a h)) r ∧ Grows wk stack r ⦄ := by
  have hcap := (H.wf.effect rfl).2
  simp only [InstrSem.exec1, InstrSem.push, InstrSem.StepResult.next.injEq] at h1
  subst h1
  simp only [InstrSem.exec1] at hnf ⊢
  rw [exec.exec_step, idx_some H.hop, bind_ok]
  dsimp only
  refine WP.spec_bind (var_cell_spec H.envR v) ?_
  intro c hc
  refine WP.spec_bind (op_get_attr_store st rq p.lits wk hplat EI ents env.es H.store c _ bs g a
    (varValue_canonical H.envR v) hc hbs) ?_
  intro r hr
  have hsp := H.rel.hsp
  exact put_to_frame (hr.resO (finish_ne_typeError hnf)) H.rel.hstack hsp
    (by simp at hcap; omega) (by simp only; omega)

/-- `EqLit tag a t` against `push lit; eq`, where `sel` reads the literal `l` (as in
    `stepSim_pushLit`) and `a` is its address. -/
theorem fusedSim_eqLit (hplat : System.Platform.numBits = 64) (tag : Std.U8) (l : Nat)
    (a t : Std.U32) (i1 : Instr) (sel : Array Cedarx.Lit → Nat → Option Value)
    (hi : ∀ env s, InstrSem.exec1 env s i1 = InstrSem.pushLit s (sel env.lits l))
    (hsel : ∀ lits v, sel lits l = some v → ∃ lit, lits[l]? = some lit ∧
      v = Cedarx.Simulate.litValue lit ∧ toU8 tag = valTag v)
    {la : Array UInt32} (hla : la[l]? = some (toU32 a))
    {E : Type} {EI : exec.Entities E} {env : InstrSem.Env}
    {s : InstrSem.State} {p : prog.Program} {st rq wk : alloc.vec.Vec Std.U8}
    {stack : alloc.vec.Vec prog.Cell} {refs : alloc.vec.Vec Std.U32}
    {fields : alloc.vec.Vec (Std.U32 × Std.U32)} {vars : exec.Vars} {ents : E} {pc sp : Std.Usize}
    (ht : t.val = s.pc + 2)
    (H : FusedHyp EI env la s p st rq wk stack vars ents pc sp (.EqLit tag a t))
    (s1 : InstrSem.State) (h1 : InstrSem.exec1 env s i1 = .next s1)
    (hnf : InstrSem.exec1 env s1 .eq ≠ .halt .fault) :
    exec.exec_step EI p st rq wk stack refs fields vars ents pc sp ⦃ r =>
      StepR st rq p.lits (InstrSem.exec1 env s1 .eq) r ∧ Grows wk stack r ⦄ := by
  have hpop := (H.wf.effect rfl).1
  rw [hi] at h1
  rcases hs : sel env.lits l with _ | w
  · rw [hs] at h1; cases h1
  obtain ⟨lit, hl, rfl, htag⟩ := hsel _ _ hs
  obtain ⟨a', ha', hm⟩ := H.envR.lits l lit hl
  rw [hla] at ha'; cases ha'
  rw [hs] at h1
  simp only [InstrSem.pushLit, InstrSem.push, InstrSem.StepResult.next.injEq] at h1
  subst h1
  obtain ⟨v1, rest, hs1⟩ := stack_cons s (by have := H.rel.hsp; simp at hpop; omega)
  obtain ⟨hsp, ⟨c0, hc0, hcv⟩, hrest⟩ := H.rel.top hs1
  have hk1 := H.rel.canon1 hs1
  simp only [InstrSem.exec1, InstrSem.binary, hs1, apply₂]
  rw [exec.exec_step, idx_some H.hop, bind_ok]
  dsimp only
  refine read1i stack sp _ c0 (by omega) H.rel.hle hc0 ?_
  intro i hi
  refine WP.spec_bind (cref_ocorr _ tag a _ htag (litValue_tag lit).1 (litValue_tag lit).2 hm) ?_
  intro c1 hc1
  refine WP.spec_bind (cell_eq_corr st rq p.lits wk hplat hk1 (litValue_canonical lit) hcv hc1) ?_
  intro b hb
  refine WP.spec_bind (cbool_ocorr (Mem.ofVecs st rq p.lits wk) b
    (v1 == Cedarx.Simulate.litValue lit) ?_) ?_
  · rw [Bool.eq_iff_iff, hb]; simp
  intro c hc
  have hle := H.rel.hle
  exact put_to_frame (R := .ok (.prim (.bool (v1 == Cedarx.Simulate.litValue lit))))
    ⟨by simpa [InstrSem.erase, erase_prim] using hc, by simp [erase_prim, canonical_prim]⟩
    hrest (by scalar_tac) (by scalar_tac) (by simp only; omega)

/-- `VarEqLit v tag a t` against `ldvar_ v; push lit; eq`, from the state after `ldvar_`: the
    cell of the variable takes the place of the cell `ldvar_` would push. -/
theorem fusedSim_varEqLit (hplat : System.Platform.numBits = 64) (v : prog.Var) (tag : Std.U8)
    (l : Nat) (a t : Std.U32) (i2 : Instr) (sel : Array Cedarx.Lit → Nat → Option Value)
    (hi : ∀ env s, InstrSem.exec1 env s i2 = InstrSem.pushLit s (sel env.lits l))
    (hsel : ∀ lits v, sel lits l = some v → ∃ lit, lits[l]? = some lit ∧
      v = Cedarx.Simulate.litValue lit ∧ toU8 tag = valTag v)
    {la : Array UInt32} (hla : la[l]? = some (toU32 a))
    {E : Type} {EI : exec.Entities E} {env : InstrSem.Env}
    {s : InstrSem.State} {p : prog.Program} {st rq wk : alloc.vec.Vec Std.U8}
    {stack : alloc.vec.Vec prog.Cell} {refs : alloc.vec.Vec Std.U32}
    {fields : alloc.vec.Vec (Std.U32 × Std.U32)} {vars : exec.Vars} {ents : E} {pc sp : Std.Usize}
    (ht : t.val = s.pc + 3)
    (H : FusedHyp EI env la s p st rq wk stack vars ents pc sp (.VarEqLit v tag a t))
    (s2 : InstrSem.State)
    (h2 : InstrSem.exec1 env
      { pc := s.pc + 1, stack := InstrSem.varValue env.req (toVar v) :: s.stack } i2 = .next s2)
    (hnf : InstrSem.exec1 env s2 .eq ≠ .halt .fault) :
    exec.exec_step EI p st rq wk stack refs fields vars ents pc sp ⦃ r =>
      StepR st rq p.lits (InstrSem.exec1 env s2 .eq) r ∧ Grows wk stack r ⦄ := by
  have hcap := (H.wf.effect rfl).2
  rw [hi] at h2
  rcases hs : sel env.lits l with _ | w
  · rw [hs] at h2; cases h2
  obtain ⟨lit, hl, rfl, htag⟩ := hsel _ _ hs
  obtain ⟨a', ha', hm⟩ := H.envR.lits l lit hl
  rw [hla] at ha'; cases ha'
  rw [hs] at h2
  simp only [InstrSem.pushLit, InstrSem.push, InstrSem.StepResult.next.injEq] at h2
  subst h2
  simp only [InstrSem.exec1, InstrSem.binary, apply₂]
  rw [exec.exec_step, idx_some H.hop, bind_ok]
  dsimp only
  refine WP.spec_bind (var_cell_spec H.envR v) ?_
  intro c0 hc0
  refine WP.spec_bind (cref_ocorr _ tag a _ htag (litValue_tag lit).1 (litValue_tag lit).2 hm) ?_
  intro c1 hc1
  refine WP.spec_bind (cell_eq_corr st rq p.lits wk hplat (varValue_canonical H.envR v)
    (litValue_canonical lit) hc0 hc1) ?_
  intro b hb
  refine WP.spec_bind (cbool_ocorr (Mem.ofVecs st rq p.lits wk) b
    (InstrSem.varValue env.req (toVar v) == Cedarx.Simulate.litValue lit) ?_) ?_
  · rw [Bool.eq_iff_iff, hb]; simp
  intro c hc
  have hsp := H.rel.hsp
  exact put_to_frame (R := .ok (.prim (.bool
      (InstrSem.varValue env.req (toVar v) == Cedarx.Simulate.litValue lit))))
    ⟨by simpa [InstrSem.erase, erase_prim] using hc, by simp [erase_prim, canonical_prim]⟩
    H.rel.hstack hsp (by simp at hcap; omega) (by simp only; omega)

/-- The tail of the `LtInt` and `LeInt` arms of `exec_step`, after the operands are read. -/
theorem cmp_tail {α : Type} {P : α → Prop} {stack : alloc.vec.Vec prog.Cell} {i : Std.Usize}
    {t : Std.U32} (x y : Std.I64) (f : Std.I64 → Std.I64 → Bool)
    {K : exec.Next × alloc.vec.Vec prog.Cell → Std.Result α}
    (h : (do
      let c2 ← exec.cbool (f x y)
      let r ← exec.put_to stack i t (core.result.Result.Ok c2)
      K r) ⦃ P ⦄) :
    (let (i1, j) := (x, y)
     do
      let c2 ← exec.cbool (f i1 j)
      let r ← exec.put_to stack i t (core.result.Result.Ok c2)
      K r) ⦃ P ⦄ := h

/-- `LtInt k t` (`LeInt k t`) against `pushInt k; less` (`lessEq`). -/
theorem fusedSim_cmpInt (k : Std.I64) (t : Std.U32) (op : prog.Op) (i2 : Instr)
    (hop2 : op = .Lt ∨ op = .Le)
    (hfo : (op = .Lt ∧ i2 = .less) ∨ (op = .Le ∧ i2 = .lessEq))
    (fop : prog.Op) (hfop : (op = .Lt ∧ fop = .LtInt k t) ∨ (op = .Le ∧ fop = .LeInt k t))
    {E : Type} {EI : exec.Entities E} {env : InstrSem.Env} {la : Array UInt32}
    {s : InstrSem.State} {p : prog.Program} {st rq wk : alloc.vec.Vec Std.U8}
    {stack : alloc.vec.Vec prog.Cell} {refs : alloc.vec.Vec Std.U32}
    {fields : alloc.vec.Vec (Std.U32 × Std.U32)} {vars : exec.Vars} {ents : E} {pc sp : Std.Usize}
    (ht : t.val = s.pc + 2)
    (H : FusedHyp EI env la s p st rq wk stack vars ents pc sp fop)
    (s1 : InstrSem.State) (h1 : InstrSem.exec1 env s (.pushInt (toI64 k)) = .next s1)
    (hnf : InstrSem.exec1 env s1 i2 ≠ .halt .fault) :
    exec.exec_step EI p st rq wk stack refs fields vars ents pc sp ⦃ r =>
      StepR st rq p.lits (InstrSem.exec1 env s1 i2) r ∧ Grows wk stack r ⦄ := by
  have hpop : 1 ≤ sp.val := by
    rcases hfop with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> (have := (H.wf.effect rfl).1; simpa using this)
  simp only [InstrSem.exec1, InstrSem.push, InstrSem.StepResult.next.injEq] at h1
  subst h1
  obtain ⟨v1, rest, hs1⟩ := stack_cons s (by have := H.rel.hsp; omega)
  obtain ⟨hsp, ⟨c0, hc0, hcv⟩, hrest⟩ := H.rel.top hs1
  have hle := H.rel.hle
  have hs1' : ({ pc := s.pc + 1, stack := .prim (.int (toI64 k)) :: s.stack } :
      InstrSem.State).stack = .prim (.int (toI64 k)) :: v1 :: rest := by simp [hs1]
  -- the abstract step, as `int2Sem`, or a fault
  have habs : ∀ t1 t2 a b, Tags2 op t1 t2 → v1 = numVal t1 a → .prim (.int (toI64 k)) = numVal t2 b →
      InstrSem.exec1 env { pc := s.pc + 1, stack := .prim (.int (toI64 k)) :: s.stack } i2 =
        InstrSem.finish { pc := s.pc + 1, stack := .prim (.int (toI64 k)) :: s.stack } rest
          (int2Sem env.es op t1 t2 a b) := by
    intro t1 t2 a b _ e1 e2
    rcases hfo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [InstrSem.exec1, InstrSem.binary, hs1, int2Sem, ← e1, ← e2]
  have hfault : (¬ ∃ t1 t2 a b, Tags2 op t1 t2 ∧ v1 = numVal t1 a ∧
      .prim (.int (toI64 k)) = numVal t2 b) →
      InstrSem.exec1 env { pc := s.pc + 1, stack := .prim (.int (toI64 k)) :: s.stack } i2 =
        .halt .fault := by
    intro hn
    rcases hfo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact less_fault env _ v1 _ rest hs1' hn
    · exact lessEq_fault env _ v1 _ rest hs1' hn
  rw [exec.exec_step, idx_some H.hop, bind_ok]
  rcases hfop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals dsimp only
  · refine read1i stack sp _ c0 (by omega) hle hc0 ?_
    intro i hi
    refine WP.spec_bind (cint_ocorr (Mem.ofVecs st rq p.lits wk) k (toI64 k) rfl) ?_
    intro c1 hc1
    refine WP.spec_bind (cmps_spec hcv.cellR hc1.cellR .Lt (.inl rfl)) ?_
    rintro r (⟨t1, t2, htg, e1, e2, rfl⟩ | ⟨rfl, hn⟩)
    · dsimp only
      have hR := int2Res_corr (Mem.ofVecs st rq p.lits wk) env.es _ t1 t2 htg
        (UScalar.hcast .I64 c0.pay) (UScalar.hcast .I64 c1.pay)
      simp only [int2Res] at hR
      obtain ⟨cb, hcb⟩ : ∃ cb, exec.cbool (decide (UScalar.hcast .I64 c0.pay < UScalar.hcast .I64 c1.pay)) = ok cb := by
        unfold exec.cbool; split <;> simp
      rw [hcb, bind_ok, WP.spec_ok] at hR
      refine cmp_tail _ _ (fun a b => decide (a < b)) ?_
      rw [hcb, bind_ok]
      rw [habs t1 t2 _ _ htg e1 e2]
      exact put_to_frame (hR.toO (int2Sem_scalar env.es _ t1 t2 htg _ _)) hrest (by scalar_tac)
        (by scalar_tac) (by simp only; omega)
    · dsimp only
      have hn' : ¬ ∃ t1 t2 a b, Tags2 _ t1 t2 ∧ v1 = numVal t1 a ∧
          Value.prim (.int (toI64 k)) = numVal t2 b := hn
      exact absurd (hfault hn') hnf

  · refine read1i stack sp _ c0 (by omega) hle hc0 ?_
    intro i hi
    refine WP.spec_bind (cint_ocorr (Mem.ofVecs st rq p.lits wk) k (toI64 k) rfl) ?_
    intro c1 hc1
    refine WP.spec_bind (cmps_spec hcv.cellR hc1.cellR .Le (.inr rfl)) ?_
    rintro r (⟨t1, t2, htg, e1, e2, rfl⟩ | ⟨rfl, hn⟩)
    · dsimp only
      have hR := int2Res_corr (Mem.ofVecs st rq p.lits wk) env.es _ t1 t2 htg
        (UScalar.hcast .I64 c0.pay) (UScalar.hcast .I64 c1.pay)
      simp only [int2Res] at hR
      obtain ⟨cb, hcb⟩ : ∃ cb, exec.cbool (decide (UScalar.hcast .I64 c0.pay ≤ UScalar.hcast .I64 c1.pay)) = ok cb := by
        unfold exec.cbool; split <;> simp
      rw [hcb, bind_ok, WP.spec_ok] at hR
      refine cmp_tail _ _ (fun a b => decide (a ≤ b)) ?_
      rw [hcb, bind_ok]
      rw [habs t1 t2 _ _ htg e1 e2]
      exact put_to_frame (hR.toO (int2Sem_scalar env.es _ t1 t2 htg _ _)) hrest (by scalar_tac)
        (by scalar_tac) (by simp only; omega)
    · dsimp only
      have hn' : ¬ ∃ t1 t2 a b, Tags2 _ t1 t2 ∧ v1 = numVal t1 a ∧
          Value.prim (.int (toI64 k)) = numVal t2 b := hn
      exact absurd (hfault hn') hnf

/-- `Jmp d` against `pushBool b` followed by a conditional jump `i2`, which goes to `d` from the
    state after the push. -/
theorem fusedSim_jmp (d : Std.U32) (i2 : Instr)
    {E : Type} {EI : exec.Entities E} {env : InstrSem.Env} {la : Array UInt32}
    {s : InstrSem.State} {p : prog.Program} {st rq wk : alloc.vec.Vec Std.U8}
    {stack : alloc.vec.Vec prog.Cell} {refs : alloc.vec.Vec Std.U32}
    {fields : alloc.vec.Vec (Std.U32 × Std.U32)} {vars : exec.Vars} {ents : E} {pc sp : Std.Usize}
    (H : FusedHyp EI env la s p st rq wk stack vars ents pc sp (.Jmp d))
    (s1 : InstrSem.State) (h2 : InstrSem.exec1 env s1 i2 = .next { pc := d.val, stack := s.stack }) :
    exec.exec_step EI p st rq wk stack refs fields vars ents pc sp ⦃ r =>
      StepR st rq p.lits (InstrSem.exec1 env s1 i2) r ∧ Grows wk stack r ⦄ := by
  rw [h2, exec.exec_step, idx_some H.hop, bind_ok]
  obtain ⟨hpc, hsp, hle, hst⟩ := H.rel
  simp only [lift, bind_ok, WP.spec_ok, StepR]
  exact ⟨⟨by rw [U32.cast_Usize_val_eq], hsp, hle, hst⟩, grows_same⟩

/-- **One step of a superinstruction.** From related states, when the first instruction of
    the pair continues to `s1` and the second one does not fault there, `exec_step` on the
    superinstruction gives what the second instruction gives at `s1`. -/
theorem fused_sim (hplat : System.Platform.numBits = 64) {i1 i2 : Instr} {op : prog.Op}
    {E : Type} {EI : exec.Entities E} {env : InstrSem.Env} {la : Array UInt32}
    {s : InstrSem.State} {p : prog.Program} {st rq wk : alloc.vec.Vec Std.U8}
    {stack : alloc.vec.Vec prog.Cell} {refs : alloc.vec.Vec Std.U32}
    {fields : alloc.vec.Vec (Std.U32 × Std.U32)} {vars : exec.Vars} {ents : E} {pc sp : Std.Usize}
    (hF : FusedRel p.lits la s.pc i1 i2 op)
    (H : FusedHyp EI env la s p st rq wk stack vars ents pc sp op)
    (s1 : InstrSem.State) (h1 : InstrSem.exec1 env s i1 = .next s1)
    (hnf : InstrSem.exec1 env s1 i2 ≠ .halt .fault) :
    exec.exec_step EI p st rq wk stack refs fields vars ents pc sp ⦃ r =>
      StepR st rq p.lits (InstrSem.exec1 env s1 i2) r ∧ Grows wk stack r ⦄ := by
  cases hF with
  | varAttr v a h bs g t hbs ht => exact fusedSim_varAttr hplat v a h bs g t hbs ht H s1 h1 hnf
  | eqStr l a t hla ht =>
    refine fusedSim_eqLit hplat _ l a t _ InstrSem.strLit (fun _ _ => rfl) ?_ hla ht H s1 h1 hnf
    intro lits v h
    simp only [InstrSem.strLit] at h
    split at h
    · rename_i str hl; cases h
      exact ⟨_, hl, rfl, by simp [valTag, mem.TAG_STR]; rfl⟩
    · cases h
  | eqUid l a t hla ht =>
    refine fusedSim_eqLit hplat _ l a t _ InstrSem.uidLit (fun _ _ => rfl) ?_ hla ht H s1 h1 hnf
    intro lits v h
    simp only [InstrSem.uidLit] at h
    split at h
    · rename_i u hl; cases h
      exact ⟨_, hl, rfl, by simp [valTag, mem.TAG_UID]; rfl⟩
    · cases h
  | eqIp l a t hla ht =>
    refine fusedSim_eqLit hplat _ l a t _ InstrSem.ipLit (fun _ _ => rfl) ?_ hla ht H s1 h1 hnf
    intro lits v h
    simp only [InstrSem.ipLit] at h
    split at h
    · rename_i ip hl; cases h
      exact ⟨_, hl, rfl, by simp [valTag, mem.TAG_IP]; rfl⟩
    · cases h
  | ltInt k t ht =>
    exact fusedSim_cmpInt k t .Lt .less (.inl rfl) (.inl ⟨rfl, rfl⟩) _ (.inl ⟨rfl, rfl⟩) ht H s1 h1
      hnf
  | leInt k t ht =>
    exact fusedSim_cmpInt k t .Le .lessEq (.inr rfl) (.inr ⟨rfl, rfl⟩) _ (.inr ⟨rfl, rfl⟩) ht H s1
      h1 hnf
  | setResLit k b t ht => exact absurd (by simp [InstrSem.exec1]) hnf
  | jmpFalse b t1 d hd | jmpTrue b t1 d hd =>
    refine fusedSim_jmp d _ H s1 ?_
    simp only [InstrSem.exec1, InstrSem.push, InstrSem.StepResult.next.injEq] at h1
    subst h1
    cases b <;> simp_all [InstrSem.exec1, InstrSem.jumpIf]

/-- The first instruction of a pair continues at the next position, with one more value on the
    stack. -/
theorem FusedRel.first {li : alloc.vec.Vec Std.U8} {la : Array UInt32} {pc : Nat}
    {i1 i2 : Instr} {op : prog.Op} (h : FusedRel li la pc i1 i2 op) (env : InstrSem.Env)
    (s : InstrSem.State) (s1 : InstrSem.State) (h1 : InstrSem.exec1 env s i1 = .next s1) :
    s1.pc = s.pc + 1 ∧ s1.stack.length = s.stack.length + 1 := by
  cases h <;> simp only [InstrSem.exec1, InstrSem.push, InstrSem.pushLit] at h1
  all_goals first
    | (cases h1; simp)
    | (split at h1 <;> simp_all [InstrSem.push]; (try (cases h1; simp)))
    | skip

/-- The first instruction of a pair stops only by a fault (a bad literal index). -/
theorem FusedRel.first_halt {li : alloc.vec.Vec Std.U8} {la : Array UInt32} {pc : Nat}
    {i1 i2 : Instr} {op : prog.Op} (h : FusedRel li la pc i1 i2 op) (env : InstrSem.Env)
    (s : InstrSem.State) (o : InstrSem.Outcome) (h1 : InstrSem.exec1 env s i1 = .halt o) :
    o = .fault := by
  cases h <;> simp only [InstrSem.exec1, InstrSem.push, InstrSem.pushLit] at h1
  all_goals first
    | cases h1
    | (split at h1 <;> simp_all [InstrSem.push])

/-- The pair continues at the jump target of the superinstruction, with the stack height of its
    effect. -/
theorem FusedRel.second {li : alloc.vec.Vec Std.U8} {la : Array UInt32} {pc : Nat}
    {i1 i2 : Instr} {op : prog.Op} (h : FusedRel li la pc i1 i2 op) (env : InstrSem.Env)
    (s s1 s2 : InstrSem.State) (hpc : s.pc = pc) (h1 : InstrSem.exec1 env s i1 = .next s1)
    (h2 : InstrSem.exec1 env s1 i2 = .next s2) :
    s2.pc = (Heights.succN op).2.1 ∧
      s2.stack.length = s.stack.length - (Heights.effN op).1 + (Heights.effN op).2 := by
  subst hpc
  cases h with
  | varAttr v a hh bs g t _ ht =>
    simp only [InstrSem.exec1, InstrSem.push, InstrSem.StepResult.next.injEq] at h1
    subst h1
    simp only [InstrSem.exec1, InstrSem.finish] at h2
    split at h2 <;> (try split at h2) <;> simp_all [Heights.effN, Heights.succN] <;> (subst h2; simp)
  | ltInt k t ht | leInt k t ht =>
    simp only [InstrSem.exec1, InstrSem.push, InstrSem.StepResult.next.injEq] at h1
    subst h1
    simp only [InstrSem.exec1, InstrSem.binary] at h2
    rcases hs : s.stack with _ | ⟨v1, rest⟩ <;> simp only [hs] at h2
    · cases h2
    · simp only [InstrSem.finish] at h2
      split at h2 <;> (try split at h2) <;> simp_all [Heights.effN, Heights.succN] <;>
        (subst h2; simp)
  | eqStr l a t _ ht | eqUid l a t _ ht | eqIp l a t _ ht =>
    simp only [InstrSem.exec1, InstrSem.pushLit] at h1
    split at h1
    · simp only [InstrSem.push, InstrSem.StepResult.next.injEq] at h1
      subst h1
      simp only [InstrSem.exec1, InstrSem.binary] at h2
      rcases hs : s.stack with _ | ⟨v1, rest⟩ <;> simp only [hs] at h2
      · cases h2
      · simp only [InstrSem.finish] at h2
        split at h2 <;> (try split at h2) <;> simp_all [Heights.effN, Heights.succN] <;>
          (subst h2; simp)
    · cases h1
  | setResLit k b t _ => simp [InstrSem.exec1] at h2
  | jmpFalse b t1 d hd | jmpTrue b t1 d hd =>
    simp only [InstrSem.exec1, InstrSem.push, InstrSem.StepResult.next.injEq] at h1
    subst h1
    simp only [InstrSem.exec1, InstrSem.jumpIf, InstrSem.StepResult.next.injEq] at h2
    subst h2
    cases b <;> simp_all [Heights.effN, Heights.succN]

/-- **One step of `VarEqLit`.** From related states, when `ldvar_` continues to `s1`, the push of
    the literal to `s2`, and `eq` does not fault there, `exec_step` on the superinstruction gives
    what `eq` gives at `s2`. -/
theorem fused3_sim (hplat : System.Platform.numBits = 64) {i1 i2 i3 : Instr} {op : prog.Op}
    {E : Type} {EI : exec.Entities E} {env : InstrSem.Env} {la : Array UInt32}
    {s : InstrSem.State} {p : prog.Program} {st rq wk : alloc.vec.Vec Std.U8}
    {stack : alloc.vec.Vec prog.Cell} {refs : alloc.vec.Vec Std.U32}
    {fields : alloc.vec.Vec (Std.U32 × Std.U32)} {vars : exec.Vars} {ents : E} {pc sp : Std.Usize}
    (hF : Fused3Rel p.lits la s.pc i1 i2 i3 op)
    (H : FusedHyp EI env la s p st rq wk stack vars ents pc sp op)
    (s1 s2 : InstrSem.State) (h1 : InstrSem.exec1 env s i1 = .next s1)
    (h2 : InstrSem.exec1 env s1 i2 = .next s2)
    (hnf : InstrSem.exec1 env s2 i3 ≠ .halt .fault) :
    exec.exec_step EI p st rq wk stack refs fields vars ents pc sp ⦃ r =>
      StepR st rq p.lits (InstrSem.exec1 env s2 i3) r ∧ Grows wk stack r ⦄ := by
  obtain ⟨v, tag, a, t, rfl, rfl, hF2⟩ := hF
  simp only [InstrSem.exec1, InstrSem.push, InstrSem.StepResult.next.injEq] at h1
  subst h1
  cases hF2 with
  | eqStr l _ _ hla ht =>
    refine fusedSim_varEqLit hplat v _ l a t _ InstrSem.strLit (fun _ _ => rfl) ?_ hla
      (by omega) H s2 h2 hnf
    intro lits w h
    simp only [InstrSem.strLit] at h
    split at h
    · rename_i str hl; cases h
      exact ⟨_, hl, rfl, by simp [valTag, mem.TAG_STR]; rfl⟩
    · cases h
  | eqUid l _ _ hla ht =>
    refine fusedSim_varEqLit hplat v _ l a t _ InstrSem.uidLit (fun _ _ => rfl) ?_ hla
      (by omega) H s2 h2 hnf
    intro lits w h
    simp only [InstrSem.uidLit] at h
    split at h
    · rename_i u hl; cases h
      exact ⟨_, hl, rfl, by simp [valTag, mem.TAG_UID]; rfl⟩
    · cases h
  | eqIp l _ _ hla ht =>
    refine fusedSim_varEqLit hplat v _ l a t _ InstrSem.ipLit (fun _ _ => rfl) ?_ hla
      (by omega) H s2 h2 hnf
    intro lits w h
    simp only [InstrSem.ipLit] at h
    split at h
    · rename_i ip hl; cases h
      exact ⟨_, hl, rfl, by simp [valTag, mem.TAG_IP]; rfl⟩
    · cases h

/-! ### `fuse` and `fuse_program` -/

/-- `fused_at a b t` returned `some f`. -/
def FusedAt (a b : prog.Op) (t : Std.U32) (f : prog.Op) : Prop :=
  (∃ v n g, a = .LoadVar v ∧ b = .GetAttr n g ∧ f = .VarAttr v n g t) ∨
  (∃ tag r, a = .PushRef tag r ∧ b = .Eq ∧ f = .EqLit tag r t) ∨
  (∃ k, a = .PushInt k ∧ b = .Lt ∧ f = .LtInt k t) ∨
  (∃ k, a = .PushInt k ∧ b = .Le ∧ f = .LeInt k t) ∨
  (∃ c k, a = .PushBool c ∧ b = .SetRes k ∧ f = .SetResLit k c t) ∨
  (∃ c t1, a = .PushBool c ∧ b = .JmpFalse t1 ∧ f = .Jmp (if c then t else t1)) ∨
  (∃ c t1, a = .PushBool c ∧ b = .JmpTrue t1 ∧ f = .Jmp (if c then t1 else t))

theorem clone_u8_spec (n : alloc.vec.Vec Std.U8) :
    alloc.vec.CloneVec.clone core.clone.CloneU8 n ⦃ n' => n' = n ⦄ := by
  unfold alloc.vec.CloneVec.clone
  apply WP.spec_bind (Slice.clone_spec (fun x _ => rfl))
  intro s' hs
  simp [← hs]

theorem fused_at_spec (a b : prog.Op) (t : Std.U32) :
    prog.fused_at a b t ⦃ r => ∀ f, r = some f → FusedAt a b t f ⦄ := by
  unfold prog.fused_at
  cases a
  case LoadVar v =>
    cases b
    case GetAttr n g =>
      simp only
      apply WP.spec_bind (clone_u8_spec n)
      rintro n' rfl
      simp only [WP.spec_ok, Option.some.injEq]
      rintro f rfl
      exact .inl ⟨v, n', g, rfl, rfl, rfl⟩
    all_goals simp
  case PushRef tag r =>
    cases b
    case Eq => simp only [WP.spec_ok, Option.some.injEq]; rintro f rfl; exact .inr (.inl ⟨tag, r, rfl, rfl, rfl⟩)
    all_goals simp
  case PushInt k =>
    cases b
    case Lt => simp only [WP.spec_ok, Option.some.injEq]; rintro f rfl; exact .inr (.inr (.inl ⟨k, rfl, rfl, rfl⟩))
    case Le => simp only [WP.spec_ok, Option.some.injEq]; rintro f rfl; exact .inr (.inr (.inr (.inl ⟨k, rfl, rfl, rfl⟩)))
    all_goals simp
  case PushBool c =>
    cases b
    case SetRes k =>
      simp only [WP.spec_ok, Option.some.injEq]; rintro f rfl
      exact .inr (.inr (.inr (.inr (.inl ⟨c, k, rfl, rfl, rfl⟩))))
    case JmpFalse t1 =>
      cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, Option.some.injEq] <;>
        rintro f rfl <;> exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, t1, rfl, rfl, by simp⟩)))))
    case JmpTrue t1 =>
      cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, Option.some.injEq] <;>
        rintro f rfl <;> exact .inr (.inr (.inr (.inr (.inr (.inr ⟨_, t1, rfl, rfl, by simp⟩)))))
    all_goals simp
  all_goals simp

/-- Instruction `q` of `fuse ops0`: instruction `q` of `ops0`, or the superinstruction of
    instructions `q` and `q + 1` of `ops0`, which continues at `q + 2`. -/
def FuseOK (ops0 : List prog.Op) (q : Nat) (x : Option prog.Op) : Prop :=
  x = ops0[q]? ∨ ∃ a b f t, ops0[q]? = some a ∧ ops0[q + 1]? = some b ∧ x = some f ∧
    t.val = q + 2 ∧ FusedAt a b t f

theorem fuse_loop_spec (ops0 : alloc.vec.Vec prog.Op) (n : Std.Usize) (hn : n.val = ops0.length)
    (ops : alloc.vec.Vec prog.Op) (pc : Std.Usize) (hlen : ops.length = ops0.length)
    (hhi : ∀ q, pc.val ≤ q → ops.val[q]? = ops0.val[q]?)
    (hlo : ∀ q, q < pc.val → FuseOK ops0.val q ops.val[q]?) :
    prog.fuse_loop ops n pc ⦃ r => r.length = ops0.length ∧
      ∀ q, FuseOK ops0.val q r.val[q]? ⦄ := by
  rw [prog.fuse_loop.eq_1]
  have hNO : prog.NO_HEIGHT.val = 4294967295 := Heights.noh_val
  split
  · rename_i hpc
    step as ⟨i, hi⟩
    -- the instructions after this iteration
    have hstep : ∀ (ops1 : alloc.vec.Vec prog.Op), ops1.length = ops0.length →
        (∀ q, pc.val + 1 ≤ q → ops1.val[q]? = ops0.val[q]?) →
        (∀ q, q < pc.val + 1 → FuseOK ops0.val q ops1.val[q]?) →
        prog.fuse_loop ops1 n i ⦃ r => r.length = ops0.length ∧
          ∀ q, FuseOK ops0.val q r.val[q]? ⦄ := by
      intro ops1 h1 h2 h3
      exact fuse_loop_spec ops0 n hn ops1 i h1 (by rw [hi]; exact h2) (by rw [hi]; exact h3)
    have hkeep : ∀ q, q < pc.val + 1 → FuseOK ops0.val q ops.val[q]? := by
      intro q hq
      rcases Nat.lt_or_ge q pc.val with h | h
      · exact hlo q h
      · exact .inl (hhi q (by omega))
    split
    · rename_i hin
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      split
      · rename_i hle
        have hpcl : pc.val < ops.length := by scalar_tac
        have hil : i.val < ops.length := by scalar_tac
        step as ⟨o, ho⟩
        step as ⟨o1, ho1⟩
        step as ⟨i3, hi3⟩
        apply WP.spec_bind (fused_at_spec o o1 i3)
        intro r hr
        cases r with
        | none =>
          simp only [Std.bind_ok]
          exact hstep ops hlen (fun q hq => hhi q (by omega)) hkeep
        | some f =>
          simp only
          step with alloc.vec.Vec.index_mut_usize_spec ops pc hpcl as ⟨y, hy1, hy2⟩
          obtain ⟨y0, yb⟩ := y
          simp only at hy2
          subst hy2
          refine WP.spec_bind (show (ok (ops.set pc f) : Std.Result _) ⦃ x => x = ops.set pc f ⦄
            by simp) ?_
          rintro _ rfl
          refine hstep (ops.set pc f) (by simp [hlen]) ?_ ?_
          · intro q hq
            rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega)]
            exact hhi q (by omega)
          · intro q hq
            rw [alloc.vec.Vec.set_val_eq]
            rcases Nat.lt_or_ge q pc.val with h | h
            · rw [List.getElem?_set_ne (by omega)]; exact hlo q h
            · have hq : q = pc.val := by omega
              subst hq
              rw [List.getElem?_set_self (by scalar_tac)]
              refine .inr ⟨o, o1, f, i3, ?_, ?_, rfl, ?_, hr f rfl⟩
              · rw [← hhi pc.val (le_refl _)]; rw [ho]; exact List.getElem?_eq_getElem _
              · rw [← hhi (pc.val + 1) (by omega)]
                rw [ho1, show pc.val + 1 = i.val by scalar_tac]; exact List.getElem?_eq_getElem _
              · scalar_tac
      · simp only [Std.bind_ok]
        exact hstep ops hlen (fun q hq => hhi q (by omega)) hkeep
    · simp only [Std.bind_ok]
      exact hstep ops hlen (fun q hq => hhi q (by omega)) hkeep
  · simp only [WP.spec_ok]
    refine ⟨hlen, fun q => ?_⟩
    rcases Nat.lt_or_ge q pc.val with h | h
    · exact hlo q h
    · exact .inl (hhi q h)
termination_by n.val - pc.val
decreasing_by all_goals scalar_decr_tac

theorem fuse_spec (ops : alloc.vec.Vec prog.Op) :
    prog.fuse ops ⦃ r => r.length = ops.length ∧ ∀ q, FuseOK ops.val q r.val[q]? ⦄ := by
  unfold prog.fuse
  exact fuse_loop_spec ops _ rfl ops 0#usize rfl (fun _ _ => rfl) (fun q h => by simp at h)

/-- `WfAt` at `pc` reads only the instruction at `pc` and the number of instructions. -/
theorem WfAt.congr {ops ops' : List prog.Op} {hs : List Std.U32} {cap pc : Nat}
    (h : Heights.WfAt ops hs cap pc) (hl : ops'.length = ops.length) (he : ops'[pc]? = ops[pc]?) :
    Heights.WfAt ops' hs cap pc := by
  intro op hop hn
  rw [he] at hop
  rw [hl]
  exact h op hop hn

/-- A superinstruction where `verify` accepted its two instructions has what `wf_at` asks, with
    the same heights (`lemma_fuse_wf_at` in `prog.rs`). -/
theorem WfAt.fused {ops ops' : List prog.Op} {hs : List Std.U32} {cap pc : Nat}
    (hcap : cap < Heights.NOH) (hl : ops'.length = ops.length)
    (h0 : Heights.WfAt ops hs cap pc) (h1 : Heights.WfAt ops hs cap (pc + 1))
    {a b f : prog.Op} {t : Std.U32} (ha : ops[pc]? = some a) (hb : ops[pc + 1]? = some b)
    (hf : ops'[pc]? = some f) (ht : t.val = pc + 2) (hfa : FusedAt a b t f) :
    Heights.WfAt ops' hs cap pc := by
  intro op hop hn
  rw [hf] at hop; cases hop
  obtain ⟨a1, a2, a3, ⟨-, af, -⟩, -⟩ := h0 a ha hn
  have hfa' := hfa
  rcases hfa' with ⟨v, n, g, rfl, rfl, rfl⟩ | ⟨tag, r, rfl, rfl, rfl⟩ | ⟨k, rfl, rfl, rfl⟩ |
    ⟨k, rfl, rfl, rfl⟩ | ⟨c, k, rfl, rfl, rfl⟩ | ⟨c, t1, rfl, rfl, rfl⟩ | ⟨c, t1, rfl, rfl, rfl⟩ <;>
  · simp only [Heights.effN, Heights.succN] at a2 a3 af
    obtain ⟨b1, b2⟩ := af (by simp)
    have hn1 : Heights.hgt hs (pc + 1) ≠ Heights.NOH := by omega
    obtain ⟨c1, c2, c3, ⟨cj, cf, -⟩, -⟩ := h1 _ hb hn1
    simp only [Heights.effN, Heights.succN] at c2 c3 cf cj
    obtain ⟨d1, d2⟩ := cf (by simp)
    have cj' := fun h => cj h
    simp only [Bool.false_eq_true, IsEmpty.forall_iff, forall_const] at cj'
    refine ⟨a1, ?_, ?_, ⟨fun _ => ⟨?_, ?_, ?_⟩, fun h => by simp [Heights.succN] at h,
      fun t' h => by simp [Heights.TblTarget] at h⟩, by simp [Heights.OpOk]⟩
    all_goals simp only [Heights.effN, Heights.succN, hl]
    all_goals (try split)
    all_goals simp only [ht, show pc + 1 + 1 = pc + 2 from rfl] at *
    all_goals omega

/-- `fuse` keeps what `verify` established: the program with the instructions `ops1` that `fuse`
    returns is checked with the heights of `p`. -/
theorem fuse_wf {p : prog.Program} (hwf : Heights.WfP p) {ops1 : alloc.vec.Vec prog.Op}
    (hlen : ops1.length = p.ops.length) (hok : ∀ k, FuseOK p.ops.val k ops1.val[k]?) :
    Heights.WfP { p with ops := ops1 } := by
  have hl : ops1.val.length = p.ops.val.length := hlen
  refine ⟨by simp only; rw [hlen]; exact hwf.ne, by simp only; rw [hlen]; exact hwf.len, hwf.h0,
    hwf.cap, fun pc hpc => ?_⟩
  simp only at hpc ⊢
  have hpc' : pc < p.ops.length := by rw [← hlen]; exact hpc
  rcases hok pc with he | ⟨a, b, f, t, ha, hb, hf, ht, hfa⟩
  · exact WfAt.congr (hwf.wfat pc hpc') hl he
  · have hpc1 : pc + 1 < p.ops.length := (List.getElem?_eq_some_iff.mp hb).1
    exact WfAt.fused hwf.cap hl (hwf.wfat pc hpc') (hwf.wfat (pc + 1) hpc1) ha hb hf ht hfa

/-- Two instructions that `fused_at` fuses, paired with the abstract instructions, give
    `FusedRel`. -/
theorem fusedRel_of {li : alloc.vec.Vec Std.U8} {la : Array UInt32} {pc : Nat} {i1 i2 : Instr}
    {a b f : prog.Op} {t : Std.U32} (h1 : OpRel li la i1 a) (h2 : OpRel li la i2 b)
    (ht : t.val = pc + 2) (hf : FusedAt a b t f) : FusedRel li la pc i1 i2 f := by
  rcases hf with ⟨v, n, g, rfl, rfl, rfl⟩ | ⟨tag, r, rfl, rfl, rfl⟩ | ⟨k, rfl, rfl, rfl⟩ |
    ⟨k, rfl, rfl, rfl⟩ | ⟨c, k, rfl, rfl, rfl⟩ | ⟨c, t1, rfl, rfl, rfl⟩ | ⟨c, t1, rfl, rfl, rfl⟩
  · cases h1; cases h2 with
    | getAttr a' h' _ _ hb => exact .varAttr v a' h' n g t hb ht
  · cases h2; cases h1 with
    | pushStr l _ ha => exact .eqStr l r t ha ht
    | pushUid l _ ha => exact .eqUid l r t ha ht
    | pushIp l _ ha => exact .eqIp l r t ha ht
  · cases h1; cases h2; exact .ltInt k t ht
  · cases h1; cases h2; exact .leInt k t ht
  · cases h1; cases h2; exact .setResLit k c t ht
  · cases h1; cases h2; exact .jmpFalse c t1 _ (by cases c <;> simp [ht])
  · cases h1; cases h2; exact .jmpTrue c t1 _ (by cases c <;> simp [ht])

/-- `fuse` keeps the pairing: the program with the instructions `ops1` that `fuse` returns pairs
    with `c` with superinstructions. -/
theorem fuse_correct {c : Compiled} {p : prog.Program} {la : Array UInt32}
    (hprog : ProgSim c p la) {ops1 : alloc.vec.Vec prog.Op}
    (hlen : ops1.length = p.ops.length) (hok : ∀ k, FuseOK p.ops.val k ops1.val[k]?) :
    FProgSim c { p with ops := ops1 } la := by
  refine ⟨by simp only; rw [hprog.size, hlen], fun k i op hi hop => ?_⟩
  simp only at hop ⊢
  rcases hok k with h | ⟨a, b, f, t, ha, hb, hf, ht, hfa⟩
  · rw [hop] at h
    exact .inl (hprog.ops k i op hi h.symm)
  · rw [hop] at hf; cases hf
    have hk1 : k + 1 < c.instrs.size := by
      rw [hprog.size]; exact (List.getElem?_eq_some_iff.mp hb).1
    have hi2 : c.instrs[k + 1]? = some c.instrs[k + 1] := Array.getElem?_eq_getElem hk1
    exact .inr (.inl ⟨_, hi2, fusedRel_of (hprog.ops k i a hi ha) (hprog.ops (k + 1) _ b hi2 hb) ht hfa⟩)

/-! ### `fuse_var_eq` -/

/-- Instruction `q` of `fuse_var_eq ops1`: instruction `q` of `ops1`, or `VarEqLit` over a `ldvar_`
    at `q` followed by an `EqLit`. -/
def VarEqOK (ops1 : List prog.Op) (q : Nat) (x : Option prog.Op) : Prop :=
  x = ops1[q]? ∨ ∃ v tag a t, ops1[q]? = some (.LoadVar v) ∧ ops1[q + 1]? = some (.EqLit tag a t) ∧
    x = some (.VarEqLit v tag a t)

theorem var_eq_at_spec (a b : prog.Op) :
    prog.var_eq_at a b ⦃ r => ∀ f, r = some f →
      ∃ v tag x t, a = .LoadVar v ∧ b = .EqLit tag x t ∧ f = .VarEqLit v tag x t ⦄ := by
  unfold prog.var_eq_at
  cases a
  case LoadVar v =>
    cases b
    case EqLit tag x t =>
      simp only [WP.spec_ok, Option.some.injEq]; rintro f rfl; exact ⟨v, tag, x, t, rfl, rfl, rfl⟩
    all_goals simp
  all_goals simp

theorem fuse_var_eq_loop_spec (ops1 : alloc.vec.Vec prog.Op) (n : Std.Usize)
    (hn : n.val = ops1.length) (ops : alloc.vec.Vec prog.Op) (pc : Std.Usize)
    (hlen : ops.length = ops1.length)
    (hhi : ∀ q, pc.val ≤ q → ops.val[q]? = ops1.val[q]?)
    (hlo : ∀ q, q < pc.val → VarEqOK ops1.val q ops.val[q]?) :
    prog.fuse_var_eq_loop ops n pc ⦃ r => r.length = ops1.length ∧
      ∀ q, VarEqOK ops1.val q r.val[q]? ⦄ := by
  rw [prog.fuse_var_eq_loop.eq_1]
  split
  · rename_i hpc
    step as ⟨i, hi⟩
    have hstep : ∀ (ops2 : alloc.vec.Vec prog.Op), ops2.length = ops1.length →
        (∀ q, pc.val + 1 ≤ q → ops2.val[q]? = ops1.val[q]?) →
        (∀ q, q < pc.val + 1 → VarEqOK ops1.val q ops2.val[q]?) →
        prog.fuse_var_eq_loop ops2 n i ⦃ r => r.length = ops1.length ∧
          ∀ q, VarEqOK ops1.val q r.val[q]? ⦄ := by
      intro ops2 h1 h2 h3
      exact fuse_var_eq_loop_spec ops1 n hn ops2 i h1 (by rw [hi]; exact h2) (by rw [hi]; exact h3)
    have hkeep : ∀ q, q < pc.val + 1 → VarEqOK ops1.val q ops.val[q]? := by
      intro q hq
      rcases Nat.lt_or_ge q pc.val with h | h
      · exact hlo q h
      · exact .inl (hhi q (by omega))
    split
    · rename_i hin
      have hpcl : pc.val < ops.length := by scalar_tac
      have hil : i.val < ops.length := by scalar_tac
      step as ⟨o, ho⟩
      step as ⟨o1, ho1⟩
      apply WP.spec_bind (var_eq_at_spec o o1)
      intro r hr
      cases r with
      | none =>
        simp only [Std.bind_ok]
        exact hstep ops hlen (fun q hq => hhi q (by omega)) hkeep
      | some f =>
        simp only
        step with alloc.vec.Vec.index_mut_usize_spec ops pc hpcl as ⟨y, hy1, hy2⟩
        obtain ⟨y0, yb⟩ := y
        simp only at hy2
        subst hy2
        refine WP.spec_bind (show (ok (ops.set pc f) : Std.Result _) ⦃ x => x = ops.set pc f ⦄
          by simp) ?_
        rintro _ rfl
        refine hstep (ops.set pc f) (by simp [hlen]) ?_ ?_
        · intro q hq
          rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (by omega)]
          exact hhi q (by omega)
        · intro q hq
          rw [alloc.vec.Vec.set_val_eq]
          rcases Nat.lt_or_ge q pc.val with h | h
          · rw [List.getElem?_set_ne (by omega)]; exact hlo q h
          · have hq : q = pc.val := by omega
            subst hq
            rw [List.getElem?_set_self (by scalar_tac)]
            obtain ⟨v, tag, x, t, rfl, rfl, rfl⟩ := hr f rfl
            refine .inr ⟨v, tag, x, t, ?_, ?_, rfl⟩
            · rw [← hhi pc.val (le_refl _)]; rw [ho]; exact List.getElem?_eq_getElem _
            · rw [← hhi (pc.val + 1) (by omega)]
              rw [ho1, show pc.val + 1 = i.val by scalar_tac]; exact List.getElem?_eq_getElem _
    · simp only [Std.bind_ok]
      exact hstep ops hlen (fun q hq => hhi q (by omega)) hkeep
  · simp only [WP.spec_ok]
    refine ⟨hlen, fun q => ?_⟩
    rcases Nat.lt_or_ge q pc.val with h | h
    · exact hlo q h
    · exact .inl (hhi q h)
termination_by n.val - pc.val
decreasing_by all_goals scalar_decr_tac

theorem fuse_var_eq_spec (ops : alloc.vec.Vec prog.Op) :
    prog.fuse_var_eq ops ⦃ r => r.length = ops.length ∧ ∀ q, VarEqOK ops.val q r.val[q]? ⦄ := by
  unfold prog.fuse_var_eq
  exact fuse_var_eq_loop_spec ops _ rfl ops 0#usize rfl (fun _ _ => rfl) (fun q h => by simp at h)

theorem fuse_program_spec (p : prog.Program) :
    prog.fuse_program p ⦃ q => ∃ ops1 : alloc.vec.Vec prog.Op, ops1.length = p.ops.length ∧
      (∀ k, FuseOK p.ops.val k ops1.val[k]?) ∧ q = { p with ops := q.ops } ∧
      q.ops.length = ops1.length ∧ ∀ k, VarEqOK ops1.val k q.ops.val[k]? ⦄ := by
  unfold prog.fuse_program
  apply WP.spec_bind (fuse_spec p.ops)
  rintro ops1 ⟨hlen, hok⟩
  apply WP.spec_bind (fuse_var_eq_spec ops1)
  rintro ops2 ⟨hlen2, hok2⟩
  simp only [WP.spec_ok]
  exact ⟨ops1, hlen, hok, trivial, hlen2, hok2⟩

/-- `VarEqLit` over `ldvar_ v; EqLit tag a t`, where `verify` accepted the two (in the program
    `fuse` returned), has what `wf_at` asks with the same heights (`lemma_fuse_var_eq_wf_at`). -/
theorem WfAt.varEq {ops ops' : List prog.Op} {hs : List Std.U32} {cap pc : Nat}
    (hcap : cap < Heights.NOH) (hl : ops'.length = ops.length)
    (h0 : Heights.WfAt ops hs cap pc) (h1 : Heights.WfAt ops hs cap (pc + 1))
    {v : prog.Var} {tag : Std.U8} {a t : Std.U32} (ha : ops[pc]? = some (.LoadVar v))
    (hb : ops[pc + 1]? = some (.EqLit tag a t)) (hf : ops'[pc]? = some (.VarEqLit v tag a t)) :
    Heights.WfAt ops' hs cap pc := by
  intro op hop hn
  rw [hf] at hop; cases hop
  obtain ⟨a1, a2, a3, ⟨-, af, -⟩, -⟩ := h0 _ ha hn
  simp only [Heights.effN, Heights.succN] at a2 a3 af
  obtain ⟨b1, b2⟩ := af (by simp)
  have hn1 : Heights.hgt hs (pc + 1) ≠ Heights.NOH := by omega
  obtain ⟨c1, c2, c3, ⟨cj, -, -⟩, -⟩ := h1 _ hb hn1
  simp only [Heights.effN, Heights.succN] at c2 c3 cj
  obtain ⟨d1, d2, d3⟩ := cj (by simp)
  refine ⟨a1, ?_, ?_, ⟨fun _ => ⟨?_, ?_, ?_⟩, fun h => by simp [Heights.succN] at h,
    fun t' h => by simp [Heights.TblTarget] at h⟩, by simp [Heights.OpOk]⟩
  all_goals simp only [Heights.effN, Heights.succN, hl]
  all_goals omega

/-- `fuse_var_eq` keeps what `verify` established and the pairing. -/
theorem fuse_var_eq_correct {c : Compiled} {p : prog.Program} {la : Array UInt32}
    (hwf : Heights.WfP p) (hprog : FProgSim c p la) {ops2 : alloc.vec.Vec prog.Op}
    (hlen : ops2.length = p.ops.length) (hok : ∀ k, VarEqOK p.ops.val k ops2.val[k]?) :
    Heights.WfP { p with ops := ops2 } ∧ FProgSim c { p with ops := ops2 } la := by
  have hl : ops2.val.length = p.ops.val.length := hlen
  refine ⟨⟨by simp only; rw [hlen]; exact hwf.ne, by simp only; rw [hlen]; exact hwf.len, hwf.h0,
    hwf.cap, fun pc hpc => ?_⟩, ⟨by simp only; rw [hprog.size, hlen], fun k i op hi hop => ?_⟩⟩
  · simp only at hpc ⊢
    have hpc' : pc < p.ops.length := by rw [← hlen]; exact hpc
    rcases hok pc with he | ⟨v, tag, a, t, ha, hb, hf⟩
    · exact WfAt.congr (hwf.wfat pc hpc') hl he
    · have hpc1 : pc + 1 < p.ops.length := (List.getElem?_eq_some_iff.mp hb).1
      exact WfAt.varEq hwf.cap hl (hwf.wfat pc hpc') (hwf.wfat (pc + 1) hpc1) ha hb hf
  · simp only at hop ⊢
    rcases hok k with h | ⟨v, tag, a, t, ha, hb, hf⟩
    · rw [hop] at h
      exact hprog.ops k i op hi h.symm
    · rw [hop] at hf; cases hf
      have hk1 : k + 1 < c.instrs.size := by
        rw [hprog.size]; exact (List.getElem?_eq_some_iff.mp hb).1
      obtain ⟨i2, hi2⟩ : ∃ i2, c.instrs[k + 1]? = some i2 := ⟨_, Array.getElem?_eq_getElem hk1⟩
      -- the `ldvar_` at `k` is an instruction of `OpRel`
      have hv : i = .loadVar (toVar v) := by
        rcases hprog.ops k i _ hi ha with h | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h, _⟩
        · cases h; rfl
        · cases h
        · cases h
      -- the `EqLit` at `k + 1` is a superinstruction of two abstract instructions
      rcases hprog.ops (k + 1) _ _ hi2 hb with h | ⟨i3, hi3, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h, _⟩
      · cases h
      · exact .inr (.inr ⟨_, i3, hi2, hi3, v, tag, a, t, hv, rfl, h⟩)
      · cases h

/-- **`fuse_program` keeps the pairing.** If `p` was checked by `verify` and pairs with `c`
    instruction by instruction, then `fuse_program p` returns a checked program `q` with the
    literal segment of `p` that pairs with `c` with superinstructions (`FProgSim`). -/
theorem fuse_program_correct {c : Compiled} {p : prog.Program} {la : Array UInt32}
    (hwf : Heights.WfP p) (hprog : ProgSim c p la) {q : prog.Program}
    (hq : prog.fuse_program p = ok q) :
    Heights.WfP q ∧ q.lits = p.lits ∧ FProgSim c q la := by
  have H := fuse_program_spec p
  rw [hq, WP.spec_ok] at H
  obtain ⟨ops1, hlen1, hok1, hqe, hlen2, hok2⟩ := H
  have hw1 := fuse_wf hwf hlen1 hok1
  have hs1 := fuse_correct hprog hlen1 hok1
  have := fuse_var_eq_correct (p := { p with ops := ops1 }) hw1 hs1 hlen2 hok2
  rw [hqe]
  exact ⟨this.1, rfl, this.2⟩

/-- The program a `PolicySet` runs, from the program `p` that `decode_policy_set` returned:
    `p` itself (`PolicySet::from_bytes`), or the program `q` that `fuse_program p` returns
    (`PolicySet::from_bytes_with`). The two constructors are in the main crate
    (`cedarx/src/authz.rs`), which is not translated. -/
def LoadProg (p q : prog.Program) : Prop :=
  q = p ∨ prog.fuse_program p = ok q

/-- **Both load paths keep the pairing.** If `p` was checked by `verify` and pairs with `c`,
    the program `q` of either load path (`LoadProg`) is checked, has the literal segment of
    `p`, and pairs with `c` with superinstructions (`FProgSim`; with none on the path without
    `fuse_program`, `ProgSim.toF`). -/
theorem loadProg_correct {c : Compiled} {p : prog.Program} {la : Array UInt32}
    (hwf : Heights.WfP p) (hprog : ProgSim c p la) {q : prog.Program}
    (hq : LoadProg p q) :
    Heights.WfP q ∧ q.lits = p.lits ∧ FProgSim c q la := by
  rcases hq with rfl | hq
  · exact ⟨hwf, rfl, hprog.toF⟩
  · exact fuse_program_correct hwf hprog hq

end CedarxProofs
