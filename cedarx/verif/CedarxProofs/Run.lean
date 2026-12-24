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

import CedarxProofs.StepMore
import CedarxProofs.Loop
import CedarxProofs.JmpAct

/-!
# The whole run of the Rust VM against `InstrSem.run`

`exec_simulates_run` instantiates `Loop.exec_sim` with the per-step relations of `Step.lean`.

* `ProgSim c p la` pairs the abstract program `c` with the Rust program `p` instruction by
  instruction: each pair is one of the pairs `OpRel` lists, each of which has a `stepSim_*`
  theorem (`OpRel.sim`).
* `StackFits` is what `prog.verify` establishes about the stack heights, stated on the
  abstract run: at every reachable state whose step does not fault, the instruction pops at
  most the height of the stack and the height after it is at most `p.cap`.
* The working arena only grows by appending during a run (`Grows`), and `OCorr` is preserved
  by such growth (`OCorr.extend`, `Build.lean`), so the environment relation `EnvR` established for the
  initial (empty) working arena holds for the whole run. The store relation `StoreR` is a
  hypothesis for every working arena: it mentions the address a UID is read from, which the
  instance may use (`exec.Resolved`), so it does not follow from growth for every instance.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx.Packed
open Cedar.Spec
open Cedar.Data

namespace CedarxProofs

/-- Appending to the working arena extends the memory. -/
theorem memExt_ofVecs {st rq li wk wk' : alloc.vec.Vec Std.U8} {xs : List Std.U8}
    (h : wk'.val = wk.val ++ xs) : MExt (Mem.ofVecs st rq li wk) (Mem.ofVecs st rq li wk') := by
  intro a
  unfold Mem.seg Mem.ofVecs
  split_ifs
  all_goals first
    | exact BExt.refl _
    | exact BExt.of_append (xs := xs.map toU8) (by simp [toBytes, h])

theorem StackR.mono {m m' : Mem} (h : MExt m m') {cells : List prog.Cell} :
    ∀ {vs : List Value}, StackR m cells vs → StackR m' cells vs
  | [], _ => trivial
  | _ :: _, ⟨⟨c, h1, h2⟩, hk, h3⟩ => ⟨⟨c, h1, h2.extend h⟩, hk, StackR.mono h h3⟩

theorem RRel.mono {m m' : Mem} (h : MExt m m') {s : Cedarx.InstrSem.State}
    {stack : alloc.vec.Vec prog.Cell} {pc sp : Std.Usize} (hr : RRel m s stack pc sp) :
    RRel m' s stack pc sp :=
  ⟨hr.hpc, hr.hsp, hr.hle, hr.hstack.mono h⟩

theorem EnvR.mono {E : Type} {m m' : Mem} (h : MExt m m') {env : Cedarx.InstrSem.Env}
    {la : Array UInt32} {EI : exec.Entities E} {vars : exec.Vars} {ents : E}
    (he : EnvR m env la EI vars ents) : EnvR m' env la EI vars ents where
  lits l lit hl := by
    obtain ⟨a, ha, hm⟩ := he.lits l lit hl
    exact ⟨a, ha, hm.extend h⟩
  principal := he.principal.extend h
  action := he.action.extend h
  resource := he.resource.extend h
  context := he.context.extend h
  ctxCanon := he.ctxCanon

/-- What `EntOpt` says of an id extends with the memory: the attribute and tag records of the
    entity are in the store segment, which only grows. -/
theorem EntOpt.mono {E : Type} {m m' : Mem} (h : MExt m m') {EI : exec.Entities E} {ents : E}
    {es : Entities} {u : EntityUID} {r : Option Std.U32} (hr : EntOpt m EI ents es u r) :
    EntOpt m' EI ents es u r := by
  cases r with
  | none => exact hr
  | some id =>
    obtain ⟨d, hd, hed⟩ := hr
    obtain ⟨a1, h1, c1, o1⟩ := hed.attrs
    obtain ⟨a2, h2, c2, o2⟩ := hed.tags
    exact ⟨d, hd, ⟨⟨a1, h1, c1, o1.extend h⟩, ⟨a2, h2, c2, o2.extend h⟩, hed.ancestor⟩⟩

/-! ### Reachable states and stack heights -/

open Cedarx Cedarc

/-- The states the abstract machine reaches from `s0`. -/
inductive Reach (env : InstrSem.Env) (s0 : InstrSem.State) : InstrSem.State → Prop
  | start : Reach env s0 s0
  | step {s s' : InstrSem.State} : Reach env s0 s → InstrSem.step env s = .next s' →
      Reach env s0 s'

/-- What `prog.verify` establishes about the stack heights, stated on the abstract run from
    `s0`: at a reachable state whose step does not fault, the Rust instruction at its `pc` pops at most
    the height of the stack, and the height after it is at most `p.cap`. -/
def StackFits (env : InstrSem.Env) (p : prog.Program) (s0 : InstrSem.State) : Prop :=
  ∀ s, Reach env s0 s → InstrSem.step env s ≠ .halt .fault →
    ∀ op, p.ops.val[s.pc]? = some op →
    ∃ pop push : Std.U32, prog.effect op = ok (pop, push) ∧ pop.val ≤ s.stack.length ∧
      s.stack.length - pop.val + push.val ≤ p.cap.val

/-! ### The program relation -/

/-- The program-structure instructions fault in the expression machine (`exec1`), so their
    `StepSim` is vacuous; `exec_step` returns `Next.Prog` on them, and the program loop
    (`ProgRun.lean`) executes them. -/
theorem stepSim_prog {i : Instr} {op : prog.Op} (hi : InstrSem.exec1_stuck i = true) :
    StepSim i op := by
  intro E EI env la s p st rq wk stack refs fields vars ents pc sp _ _ hop hwf hrel hnf
  exact absurd (InstrSem.exec1_of_stuck hi) hnf

/-- The pairs of an abstract and a Rust instruction, each with a `stepSim_*` theorem; `li` is
    the literal segment and `la` the literal table. The fields are the side conditions of the
    theorems: the address of a literal, the bytes of a name, the pattern of `Like`, the
    decoding of `MkRec`. -/
inductive OpRel (li : alloc.vec.Vec Std.U8) (la : Array UInt32) : Instr → prog.Op → Prop
  | pushBool (b : Bool) : OpRel li la (.pushBool b) (.PushBool b)
  | pushInt (k : Std.I64) : OpRel li la (.pushInt (toI64 k)) (.PushInt k)
  | pushNum (kd : Cedarx.NumKind) (t : Std.U8) (k : Std.I64) : toU8 t = kd.tag →
      OpRel li la (.pushNum kd (toI64 k)) (.PushNum t k)
  | pushStr (l : Nat) (a : Std.U32) : la[l]? = some (toU32 a) →
      OpRel li la (.pushStr l) (.PushRef mem.TAG_STR a)
  | pushUid (l : Nat) (a : Std.U32) : la[l]? = some (toU32 a) →
      OpRel li la (.pushUid l) (.PushRef mem.TAG_UID a)
  | pushIp (l : Nat) (a : Std.U32) : la[l]? = some (toU32 a) →
      OpRel li la (.pushIp l) (.PushRef mem.TAG_IP a)
  | loadVar (v : prog.Var) : OpRel li la (.loadVar (toVar v)) (.LoadVar v)
  | raise (e : prog.CedarError) : OpRel li la (.raise (toCedarError e)) (.Raise e)
  | jmp (t : Std.U32) : OpRel li la (.jmp t.val) (.Jmp t)
  | jmpIfFalse (t : Std.U32) : OpRel li la (.jmpIfFalse t.val) (.JmpFalse t)
  | jmpIfTrue (t : Std.U32) : OpRel li la (.jmpIfTrue t.val) (.JmpTrue t)
  | jmpAct (tbl : List (Nat × Nat)) (rt : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)) (rd : Std.U32) :
      List.Forall₂ (fun e r => la[e.1]? = some (toU32 r.1) ∧ r.2.1.val = e.2 ∧ r.1.val / 2^30 = 2)
        tbl rt.val →
      JmpAct.TblSorted li rt.val → OpRel li la (.jmpAct .action tbl rd.val) (.JmpAct rt rd)
  | jmpUid (v : prog.Var) (tbl : List (Nat × Nat)) (rt : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32))
      (rd : Std.U32) : (v = .Principal ∨ v = .Resource) →
      List.Forall₂ (fun e r => la[e.1]? = some (toU32 r.1) ∧ r.2.1.val = e.2 ∧ r.1.val / 2^30 = 2)
        tbl rt.val →
      JmpAct.TblSorted li rt.val → OpRel li la (.jmpAct (toVar v) tbl rd.val) (.JmpUid v rt rd)
  | ret : OpRel li la .ret .Ret
  | not : OpRel li la .not .Not
  | neg : OpRel li la .neg .Neg
  | isEmpty : OpRel li la .isEmpty .IsEmpty
  | isType (ety : EntityType) (bs : alloc.vec.Vec Std.U8) :
      bs.val.map toU8 = utf8 (encName ety) → OpRel li la (.isType ety) (.IsType bs)
  | like (p : Pattern) (pat : alloc.vec.Vec prog.PatElem) :
      Like.PatCorr pat p → OpRel li la (.like p) (.Like pat)
  | eq : OpRel li la .eq .Eq
  | less : OpRel li la .less .Lt
  | lessEq : OpRel li la .lessEq .Le
  | add : OpRel li la .add .Add
  | sub : OpRel li la .sub .Sub
  | mul : OpRel li la .mul .Mul
  | mem : OpRel li la .mem .In
  | contains : OpRel li la .contains .Contains
  | containsAll : OpRel li la .containsAll .ContainsAll
  | containsAny : OpRel li la .containsAny .ContainsAny
  | hasTag : OpRel li la .hasTag .HasTag
  | getTag : OpRel li la .getTag .GetTag
  | getAttr (a : Attr) (h : Cedarx.AttrHint) (bs : alloc.vec.Vec Std.U8) (g : Std.U32) :
      bs.val.map toU8 = utf8 a → OpRel li la (.getAttr a h) (.GetAttr bs g)
  | hasAttr (a : Attr) (bs : alloc.vec.Vec Std.U8) :
      bs.val.map toU8 = utf8 a → OpRel li la (.hasAttr a) (.HasAttr bs)
  | hasAttrs (a : Attr) (as' : List Attr) (chain : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
      chain.val.map (fun x => x.val.map toU8) = (a :: as').map utf8 →
      OpRel li la (.hasAttrs a as') (.HasAttrs chain)
  | mkSet (n : Std.U32) : OpRel li la (.mkSet n.val) (.MkSet n)
  | mkRecord (ks : List Attr) (mk : prog.MkRec) : MkRecW ks mk li →
      OpRel li la (.mkRecord ks) (.MkRec mk)
  | decimalLt : OpRel li la (.ext .decimalLt) .DecLt
  | decimalLe : OpRel li la (.ext .decimalLe) .DecLe
  | decimalGt : OpRel li la (.ext .decimalGt) .DecGt
  | decimalGe : OpRel li la (.ext .decimalGe) .DecGe
  | offset : OpRel li la (.ext .offset) .DtOffset
  | durationSince : OpRel li la (.ext .durationSince) .DtSince
  | toMilliseconds : OpRel li la (.ext .toMilliseconds) .DurMs
  | toSeconds : OpRel li la (.ext .toSeconds) .DurSecs
  | toMinutes : OpRel li la (.ext .toMinutes) .DurMins
  | toHours : OpRel li la (.ext .toHours) .DurHours
  | toDays : OpRel li la (.ext .toDays) .DurDays
  | toTime : OpRel li la (.ext .toTime) .DtTime
  | toDate : OpRel li la (.ext .toDate) .DtDate
  | isIpv4 : OpRel li la (.ext .isIpv4) .IpV4
  | isIpv6 : OpRel li la (.ext .isIpv6) .IpV6
  | isLoopback : OpRel li la (.ext .isLoopback) .IpLoopback
  | isMulticast : OpRel li la (.ext .isMulticast) .IpMulticast
  | isInRange (n : Std.U32) : OpRel li la (.ext (.isInRange n.val)) (.IpRange n)
  | setRes (k : Std.U32) : OpRel li la (.setRes k.val) (.SetRes k)
  | setErr (k : Std.U32) : OpRel li la (.setErr k.val) (.SetErr k)
  | tryBeg (t : Std.U32) : OpRel li la (.tryBeg t.val) (.TryBeg t)
  | tryEnd : OpRel li la .tryEnd .TryEnd
  | pick (d : Std.U32) : OpRel li la (.pick d.val) (.Pick d)
  | dup (k : Std.U32) : OpRel li la (.dup k.val) (.Dup k)
  | nip : OpRel li la .nip .Nip
  | halt : OpRel li la .halt .Halt

theorem StepSim.ex {li : alloc.vec.Vec Std.U8} {la : Array UInt32} {i : Instr} {op : prog.Op}
    (h : StepSim i op) :
    ∃ W : alloc.vec.Vec Std.U8 → Array UInt32 → Prop, W li la ∧ StepSimS W i op :=
  ⟨fun _ _ => True, trivial, @StepSimW.toS (fun _ _ => True) i op h⟩

theorem StepSimS.ex {li : alloc.vec.Vec Std.U8} {la : Array UInt32} {i : Instr} {op : prog.Op}
    (h : StepSimS (fun _ _ => True) i op) :
    ∃ W : alloc.vec.Vec Std.U8 → Array UInt32 → Prop, W li la ∧ StepSimS W i op :=
  ⟨fun _ _ => True, trivial, @h⟩

/-- Every pair of `OpRel` has its simulation. -/
theorem OpRel.sim (hplat : System.Platform.numBits = 64) {li : alloc.vec.Vec Std.U8}
    {la : Array UInt32} {i : Instr} {op : prog.Op} (h : OpRel li la i op) :
    ∃ W : alloc.vec.Vec Std.U8 → Array UInt32 → Prop, W li la ∧ StepSimS W i op := by
  cases h with
  | pushBool b => exact StepSim.ex (stepSim_pushBool b)
  | pushInt k => exact StepSim.ex (stepSim_pushInt k)
  | pushNum kd t k ht =>
    refine StepSim.ex (stepSim_pushNum t k ?_ kd ?_)
    · rw [ht]; cases kd <;> decide
    · rw [ht]; cases kd <;> simp [Cedarx.NumKind.value, Cedarx.NumKind.tag]
  | pushStr l a ha =>
    exact ⟨fun _ la => la[l]? = some (toU32 a), ha,
      @StepSimW.toS (fun _ la => la[l]? = some (toU32 a)) _ _ (@stepSim_pushStr l a)⟩
  | pushUid l a ha =>
    exact ⟨fun _ la => la[l]? = some (toU32 a), ha,
      @StepSimW.toS (fun _ la => la[l]? = some (toU32 a)) _ _ (@stepSim_pushUid l a)⟩
  | pushIp l a ha =>
    exact ⟨fun _ la => la[l]? = some (toU32 a), ha,
      @StepSimW.toS (fun _ la => la[l]? = some (toU32 a)) _ _ (@stepSim_pushIp l a)⟩
  | loadVar v => exact StepSim.ex (stepSim_loadVar v)
  | raise e => exact StepSim.ex (stepSim_raise e)
  | jmp t => exact StepSim.ex (stepSim_jmp t)
  | jmpIfFalse t => exact StepSim.ex (stepSim_jmpIfFalse t)
  | jmpIfTrue t => exact StepSim.ex (stepSim_jmpIfTrue t)
  | jmpAct tbl rt rd hF hS =>
    exact ⟨fun li la => List.Forall₂
        (fun e r => la[e.1]? = some (toU32 r.1) ∧ r.2.1.val = e.2 ∧ r.1.val / 2^30 = 2) tbl rt.val ∧
        JmpAct.TblSorted li rt.val, ⟨hF, hS⟩,
      @StepSimW.toS _ _ _ (@JmpAct.stepSim_jmpAct hplat tbl rt rd)⟩
  | jmpUid v tbl rt rd hv hF hS =>
    exact ⟨fun li la => List.Forall₂
        (fun e r => la[e.1]? = some (toU32 r.1) ∧ r.2.1.val = e.2 ∧ r.1.val / 2^30 = 2) tbl rt.val ∧
        JmpAct.TblSorted li rt.val, ⟨hF, hS⟩,
      @StepSimW.toS _ _ _ (@JmpAct.stepSim_jmpUid hplat v hv tbl rt rd)⟩
  | ret => exact StepSim.ex stepSim_ret
  | not => exact StepSim.ex stepSim_not
  | neg => exact StepSim.ex stepSim_neg
  | isEmpty => exact StepSim.ex stepSim_isEmpty
  | isType ety bs h => exact StepSim.ex (stepSim_isType ety bs h)
  | like p pat h => exact StepSim.ex (stepSim_like p pat h)
  | eq => exact StepSim.ex (stepSim_eq hplat)
  | less => exact StepSim.ex stepSim_less
  | lessEq => exact StepSim.ex stepSim_lessEq
  | add => exact StepSim.ex stepSim_add
  | sub => exact StepSim.ex stepSim_sub
  | mul => exact StepSim.ex stepSim_mul
  | mem => exact StepSimS.ex (stepSim_in hplat)
  | contains => exact StepSim.ex (stepSim_contains hplat)
  | containsAll => exact StepSim.ex (stepSim_containsAll hplat)
  | containsAny => exact StepSim.ex (stepSim_containsAny hplat)
  | hasTag => exact StepSimS.ex (stepSim_hasTag hplat)
  | getTag => exact StepSimS.ex (stepSim_getTag hplat)
  | getAttr a h bs g hb => exact StepSimS.ex (stepSim_getAttr hplat a h bs g hb)
  | hasAttr a bs h => exact StepSimS.ex (stepSim_hasAttr hplat a bs h)
  | hasAttrs a as' chain h => exact StepSimS.ex (stepSim_hasAttrs hplat a as' chain h)
  | mkSet n => exact StepSim.ex (stepSim_mkSet hplat n)
  | mkRecord ks mk h =>
    exact ⟨fun li _ => MkRecW ks mk li, h,
      @StepSimW.toS (fun li _ => MkRecW ks mk li) _ _ (@stepSim_mkRecord hplat ks mk)⟩
  | decimalLt => exact StepSim.ex stepSim_decimalLt
  | decimalLe => exact StepSim.ex stepSim_decimalLe
  | decimalGt => exact StepSim.ex stepSim_decimalGt
  | decimalGe => exact StepSim.ex stepSim_decimalGe
  | offset => exact StepSim.ex stepSim_offset
  | durationSince => exact StepSim.ex stepSim_durationSince
  | toMilliseconds => exact StepSim.ex stepSim_toMilliseconds
  | toSeconds => exact StepSim.ex stepSim_toSeconds
  | toMinutes => exact StepSim.ex stepSim_toMinutes
  | toHours => exact StepSim.ex stepSim_toHours
  | toDays => exact StepSim.ex stepSim_toDays
  | toTime => exact StepSim.ex stepSim_toTime
  | toDate => exact StepSim.ex stepSim_toDate
  | isIpv4 => exact StepSim.ex stepSim_isIpv4
  | isIpv6 => exact StepSim.ex stepSim_isIpv6
  | isLoopback => exact StepSim.ex stepSim_isLoopback
  | isMulticast => exact StepSim.ex stepSim_isMulticast
  | isInRange n => exact StepSim.ex (stepSim_ipRange n)
  | setRes k => exact StepSim.ex (stepSim_prog rfl)
  | setErr k => exact StepSim.ex (stepSim_prog rfl)
  | tryBeg t => exact StepSim.ex (stepSim_prog rfl)
  | tryEnd => exact StepSim.ex (stepSim_prog rfl)
  | pick d => exact StepSim.ex (stepSim_prog rfl)
  | dup k => exact StepSim.ex (stepSim_dup k)
  | nip => exact StepSim.ex stepSim_nip
  | halt => exact StepSim.ex (stepSim_prog rfl)

/-- The abstract program `c` and the Rust program `p` with literal table `la` agree
    instruction by instruction: each pair is in `OpRel`. -/
structure ProgSim (c : Compiled) (p : prog.Program) (la : Array UInt32) : Prop where
  size : c.instrs.size = p.ops.length
  ops : ∀ (pc : Nat) (i : Instr) (op : prog.Op), c.instrs[pc]? = some i → p.ops.val[pc]? = some op →
    OpRel p.lits la i op

theorem ProgSim.sim (hplat : System.Platform.numBits = 64) {c : Compiled}
    {p : prog.Program} {la : Array UInt32} (h : ProgSim c p la) {pc : Nat} {i : Instr}
    {op : prog.Op} (hi : c.instrs[pc]? = some i) (hop : p.ops.val[pc]? = some op) :
    ∃ W : alloc.vec.Vec Std.U8 → Array UInt32 → Prop, W p.lits la ∧ StepSimS W i op :=
  (h.ops pc i op hi hop).sim hplat

/-! ### The run -/

/-- The Rust result of a run agrees with the abstract outcome: the same value (by `CellO`,
    and canonical) or the same Cedar error. -/
def RunR (st rq li : alloc.vec.Vec Std.U8) : InstrSem.Outcome → Loop.RunOut → Prop
  | .ok v, (.Ok (.Value c), wk, _) => CellO (Mem.ofVecs st rq li wk) v c ∧ Canonical v
  | .err e, (.Ok (.Error e'), _) => toCedarError e' = e
  | _, _ => False

/-- The relation of the run from `s0` between an abstract state and a state of the Rust loop. -/
def RunRel {E : Type} (EI : exec.Entities E) (env : InstrSem.Env) (la : Array UInt32)
    (p : prog.Program) (st rq : alloc.vec.Vec Std.U8) (vars : exec.Vars) (ents : E)
    (s0 s : InstrSem.State) (σ : Loop.LoopSt) : Prop :=
  Reach env s0 s ∧ RRel (Mem.ofVecs st rq p.lits σ.wk) s σ.stack σ.pc σ.sp ∧
  EnvR (Mem.ofVecs st rq p.lits σ.wk) env la EI vars ents ∧
  (∀ wk, StoreR (Mem.ofVecs st rq p.lits wk) EI ents env.es) ∧ p.cap.val ≤ σ.stack.length

/-- One step of the run. -/
theorem run_step (hplat : System.Platform.numBits = 64) {E : Type}
    {EI : exec.Entities E} {c : Compiled} {p : prog.Program} {la : Array UInt32}
    {req : Request} {es : Entities} {st rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} {ents : E}
    {s0 : InstrSem.State}
    (hprog : ProgSim c p la) (hfits : StackFits (InstrSem.Env.of c req es) p s0)
    (s : InstrSem.State) (σ : Loop.LoopSt)
    (hR : RunRel EI (InstrSem.Env.of c req es) la p st rq vars ents s0 s σ)
    (hnf : InstrSem.step (InstrSem.Env.of c req es) s ≠ .halt .fault) :
    Loop.stepAt EI p st rq vars ents σ ⦃ x =>
      Loop.StepSim (RunRel EI (InstrSem.Env.of c req es) la p st rq vars ents s0)
        (fun o res => StepR st rq p.lits (.halt o) (.Done res.1, res.2))
        (InstrSem.step (InstrSem.Env.of c req es) s) x ⦄ := by
  obtain ⟨hreach, hrel, henv, hsto, hcap⟩ := hR
  cases hi : c.instrs[s.pc]? with
  | none =>
    exact absurd (by simp [InstrSem.step, InstrSem.Env.of, hi]) hnf
  | some i =>
  have hstep : InstrSem.step (InstrSem.Env.of c req es) s =
      InstrSem.exec1 (InstrSem.Env.of c req es) s i := by
    simp [InstrSem.step, InstrSem.Env.of, hi]
  have hlt : s.pc < p.ops.val.length := by
    have := (Array.getElem?_eq_some_iff.mp hi).1
    rw [hprog.size] at this; exact this
  have hop : p.ops.val[s.pc]? = some p.ops.val[s.pc] := List.getElem?_eq_getElem hlt
  obtain ⟨W, hW, hsim⟩ := hprog.sim hplat hi hop
  obtain ⟨pop, push, heff, hpop, hpush⟩ := hfits s hreach hnf _ hop
  have hop' : p.ops.val[σ.pc.val]? = some p.ops.val[s.pc] := by rw [hrel.hpc]; exact hop
  have hsp := hrel.hsp
  have hwf : WfAt p.ops.val[s.pc] σ.sp σ.stack :=
    ⟨pop, push, heff, by rw [hsp]; exact hpop, by rw [hsp]; omega⟩
  have hspec := hsim EI (InstrSem.Env.of c req es) la s p st rq σ.wk σ.stack σ.refs σ.fields vars
    ents σ.pc σ.sp (hsto σ.wk) hW henv hop' hwf hrel (hstep ▸ hnf)
  apply spec_mono hspec
  rintro x ⟨hx, hg⟩
  rw [hstep]
  let Q : InstrSem.StepResult → Loop.StepOut → Prop := fun sr x =>
    StepR st rq p.lits sr x ∧ Grows σ.wk σ.stack x ∧
      ∀ s', sr = .next s' → Reach (InstrSem.Env.of c req es) s0 s'
  refine Loop.StepSim.mono (Out := fun o res => Q (.halt o) (.Done res.1, res.2))
    (fun o res h => h.1) ?_
  refine Loop.stepSim_of _ Q ?_ ?_ ?_ ?_ _ x ⟨hx, hg, fun s' hs' => Reach.step hreach (hstep ▸ hs')⟩
  · rintro s' pc2 sp2 ⟨wk', stack', refs', fields'⟩ ⟨h1, h2, h3⟩
    simp only [StepR] at h1
    obtain ⟨⟨xs, hxs⟩, hlen⟩ := h2
    exact ⟨h3 s' rfl, h1, henv.mono (memExt_ofVecs hxs), hsto, by
      simp only [Loop.LoopSt.after] at hlen ⊢; omega⟩
  · rintro s' r ⟨wk', stack', refs', fields'⟩ ⟨h1, -, -⟩
    rcases r with o | f
    · cases o <;> simp [StepR] at h1
    · cases f
      · simp [StepR] at h1
      · rfl
      · simp [StepR] at h1
  · rintro o pc2 sp2 ⟨wk', stack', refs', fields'⟩ ⟨h1, -, -⟩
    cases o <;> simp_all [StepR]
  · rintro sr ⟨wk', stack', refs', fields'⟩ ⟨h1, -, -⟩
    cases sr with
    | next => simp [StepR] at h1
    | halt o => cases o <;> simp_all [StepR]

theorem runR_of_stepR {st rq li : alloc.vec.Vec Std.U8} {o : InstrSem.Outcome}
    {res : Loop.RunOut} (h : StepR st rq li (.halt o) (.Done res.1, res.2)) (hnf : o ≠ .fault) :
    RunR st rq li o res ∨ res.1 = .Err .OutOfMemory := by
  obtain ⟨r, wk, stack, refs, fields⟩ := res
  rcases r with (c | e | _) | f
  · cases o <;> simp_all [StepR, RunR]
  · cases o <;> simp_all [StepR, RunR]
  · cases o <;> simp_all [StepR]
  · cases f
    · cases o <;> simp_all [StepR]
    · exact .inr rfl
    · cases o <;> simp_all [StepR]

/-- The Rust VM simulates `InstrSem.run`: when the abstract run of `c` ends with a value or a
    Cedar error within `fuel` steps, `exec.exec` returns the same value or error, or runs out of
    memory. -/
theorem exec_simulates_run (hplat : System.Platform.numBits = 64) {E : Type}
    (EI : exec.Entities E) (c : Compiled) (p : prog.Program) (la : Array UInt32)
    (req : Request) (es : Entities) (st rq wk : alloc.vec.Vec Std.U8)
    (stack : alloc.vec.Vec prog.Cell) (refs : alloc.vec.Vec Std.U32)
    (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (vars : exec.Vars) (ents : E)
    (hprog : ProgSim c p la) (hfits : StackFits (InstrSem.Env.of c req es) p ⟨0, []⟩)
    (henv : ∀ wk0 : alloc.vec.Vec Std.U8, wk0.val = [] →
      EnvR (Mem.ofVecs st rq p.lits wk0) (InstrSem.Env.of c req es) la EI vars ents)
    (hsto : ∀ wk0 : alloc.vec.Vec Std.U8,
      StoreR (Mem.ofVecs st rq p.lits wk0) EI ents es)
    (fuel : Nat) (o : InstrSem.Outcome) (ho : InstrSem.run fuel c req es = o)
    (hfuel : o ≠ .outOfFuel) (hnf : o ≠ .fault) :
    exec.exec EI p st rq wk stack refs fields vars ents ⦃ res =>
      RunR st rq p.lits o res ∨ res.1 = .Err .OutOfMemory ⦄ := by
  subst ho
  have hInit : ∀ (wk' : alloc.vec.Vec Std.U8) (stack' : alloc.vec.Vec prog.Cell),
      wk'.val = [] → p.cap.val ≤ stack'.length → stack'.val.take stack.length = stack.val →
      RunRel EI (InstrSem.Env.of c req es) la p st rq vars ents ⟨0, []⟩ ⟨0, []⟩
        ⟨wk', stack', refs, fields, 0#usize, 0#usize⟩ := by
    intro wk' stack' hwk hl _
    exact ⟨.start, ⟨by simp, by simp, by simp, trivial⟩, henv wk' hwk, hsto, hl⟩
  apply spec_mono (Loop.exec_sim c req es _ _ (run_step hplat hprog hfits) wk stack refs fields
    hInit fuel hfuel hnf)
  rintro res (h | h)
  · exact runR_of_stepR h hnf
  · exact .inr h

end CedarxProofs
