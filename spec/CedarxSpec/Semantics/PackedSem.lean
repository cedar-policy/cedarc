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
  CedarxSpec.Semantics.PackedSem — total operational semantics of the packed VM.

  The executable loop `go` (VM.lean) fuses one-instruction-execution with the
  whole run and threads its state as separate arguments so the backend mutates
  in place. That shape is fast but has no single-step notion to relate to the
  Cedar spec evaluator.

  This module gives the total single-step semantics of the packed VM, one of
  the semantics the top-level theorems (`CedarxSpec/Thm/VM.lean`) are about:

    Config    — the full machine state as one record.
    SemEnv    — the read-only context (program, request, store).
    stepInstr — one given expression instruction, returns `next`/`halt`;
                includes the arena checks that halt with `outOfMemory`.
    PConfig, pstepInstr, pstep — the program machine on top of it: result
                slots, the error handler, `pick` and `halt`; `pstep` fetches
                at `pc`.
    pexec     — total, iterates `pstep` on fuel (structural on `Nat`).
    semRunProg — mirrors `runProgFull`'s initial state and calls `pexec`.

  `stepInstr` reuses the exact arena/store helpers the executable uses (`refEq`,
  `cellEq`, `cellFromRef`, `ensureRef`, `copyValue`, `collectRefsP`,
  `buildRecFieldsP`, `dedupRefs`, `recFind`, `hasAttrChainP`, `anyMemUid`,
  `anyInSet`, `setMem`, `setSubset`), so there is one meaning per operation. Each
  `stepInstr` branch is the corresponding `go` branch with the tail call replaced by
  `.next { … }` and the terminal returns replaced by `.halt outcome arena`.

  `Thm/VM/Refines.lean` proves the executable loop computes this semantics:

    theorem runProgFull_eq_semRunProg :
      runProgFull prog nres req store seed = semRunProg prog nres req store seed
-/
module

public import CedarxSpec.Exec.VM

namespace Cedarx.Packed

open Cedar.Spec
open Cedar.Data

/-- The full machine state as one record (the proof object; not used by the fast
    executable `go`, which keeps these as separate arguments). -/
public structure Config where
  pc    : Nat
  sp    : Nat
  tags  : ByteArray
  pays  : Array UInt64
  arena : Arena
deriving Inhabited

/-- Read-only execution context. -/
public structure SemEnv where
  prog  : PProgram
  req   : Request
  store : Store
deriving Inhabited

/-- Result of one instruction: either a new configuration or a terminal outcome
    together with the arena at the point of halting. -/
public inductive StepOut where
  | next (c : Config)
  | halt (o : POutcome) (arena : Arena)
deriving Inhabited

/-- One instruction `instr` on configuration `c`. Total: a single pattern match,
    no recursion. Mirrors one `go` branch per instruction; `.next` is the `go` tail call's updated state,
    `.halt` is a `go` terminal return. The `pc`-out-of-range and `ret` cases and
    all error returns are `.halt`. -/
public def stepInstr (env : SemEnv) (c : Config) (instr : PInstr) : StepOut :=
  let pc := c.pc; let sp := c.sp; let tags := c.tags; let pays := c.pays; let arena := c.arena
  let store := env.store; let req := env.req
    match instr with
    | .pshbol b =>
      .next { pc := pc+1, sp := sp+1, tags := tags.set! sp TAG_BOOL, pays := pays.set! sp (if b then 1 else 0), arena }
    | .pshint i =>
      .next { pc := pc+1, sp := sp+1, tags := tags.set! sp TAG_INT, pays := pays.set! sp i.toUInt64, arena }
    | .pshnum t i =>
      .next { pc := pc+1, sp := sp+1, tags := tags.set! sp t, pays := pays.set! sp i.toUInt64, arena }
    | .pshref t r =>
      .next { pc := pc+1, sp := sp+1, tags := tags.set! sp t, pays := pays.set! sp r.toUInt64, arena }
    | .ldvar_ v =>
      let val : Value := match v with
        | .principal => .prim (.entityUID req.principal)
        | .action    => .prim (.entityUID req.action)
        | .resource  => .prim (.entityUID req.resource)
        | .context   => .record req.context
      match eraseP arena val with
      | some (a, r) =>
        if a.fits then
          .next { pc := pc+1, sp := sp+1, tags := tags.set! sp (a.tag r), pays := pays.set! sp r.toUInt64, arena := a }
        else .halt .outOfMemory a
      | none => .halt .fault default
    | .jmpalw t => .next { pc := t, sp, tags, pays, arena }
    | .jmpact v tbl d =>
      match varUid req v with
      | some u => .next { pc := actTargetP arena u tbl d, sp, tags, pays, arena }
      | none => .halt .fault arena
    | .jmpfal t =>
      let vv := pays[sp-1]!
      .next { pc := (if vv == 0 then t else pc+1), sp := sp-1, tags, pays, arena }
    | .jmptru t =>
      let vv := pays[sp-1]!
      .next { pc := (if vv != 0 then t else pc+1), sp := sp-1, tags, pays, arena }
    | .notbol =>
      let vv := pays[sp-1]!
      .next { pc := pc+1, sp, tags, pays := pays.set! (sp-1) (if vv == 0 then 1 else 0), arena }
    | .negint =>
      match (pays[sp-1]!).toInt64.neg? with
      | some r => .next { pc := pc+1, sp, tags, pays := pays.set! (sp-1) r.toUInt64, arena }
      | none => .halt (.err .arithBoundsError) arena
    | .isempt =>
      let empty := arena.setCount (pays[sp-1]!).toUInt32 == 0
      .next { pc := pc+1, sp, tags := tags.set! (sp-1) TAG_BOOL, pays := pays.set! (sp-1) (if empty then 1 else 0), arena }
    | .istype ety =>
      let ok := arena.readUidType (pays[sp-1]!).toUInt32 == ety
      .next { pc := pc+1, sp, tags := tags.set! (sp-1) TAG_BOOL, pays := pays.set! (sp-1) (if ok then 1 else 0), arena }
    | .strlik p =>
      let ok := wildcardMatch (arena.readStr (pays[sp-1]!).toUInt32) p
      .next { pc := pc+1, sp, tags := tags.set! (sp-1) TAG_BOOL, pays := pays.set! (sp-1) (if ok then 1 else 0), arena }
    | .eqcell =>
      let t2 := tags.get! (sp-1); let p2 := pays[sp-1]!
      let t1 := tags.get! (sp-2); let p1 := pays[sp-2]!
      match cellEq (arena.size * arena.size + 1) arena t1 p1 t2 p2 with
      | .outOfFuel => .halt .outOfFuel arena
      | b => .next { pc := pc+1, sp := sp-1, tags := tags.set! (sp-2) TAG_BOOL, pays := pays.set! (sp-2) (if b == .yes then 1 else 0), arena }
    | .lssint =>
      let j := (pays[sp-1]!).toInt64; let i := (pays[sp-2]!).toInt64
      .next { pc := pc+1, sp := sp-1, tags := tags.set! (sp-2) TAG_BOOL, pays := pays.set! (sp-2) (if i < j then 1 else 0), arena }
    | .leqint =>
      let j := (pays[sp-1]!).toInt64; let i := (pays[sp-2]!).toInt64
      .next { pc := pc+1, sp := sp-1, tags := tags.set! (sp-2) TAG_BOOL, pays := pays.set! (sp-2) (if i ≤ j then 1 else 0), arena }
    | .addint | .subint | .mulint =>
      let j := (pays[sp-1]!).toInt64; let i := (pays[sp-2]!).toInt64
      let res := match instr with | .addint => i.add? j | .subint => i.sub? j | _ => i.mul? j
      match res with
      | some r => .next { pc := pc+1, sp := sp-1, tags := tags.set! (sp-2) TAG_INT, pays := pays.set! (sp-2) r.toUInt64, arena }
      | none => .halt (.err .arithBoundsError) arena
    | .inuids =>
      let t2 := tags.get! (sp-1); let p2 := (pays[sp-1]!).toUInt32
      let r1 := (pays[sp-2]!).toUInt32
      let st := arena.readUidType r1; let se := arena.readUidEid r1
      let b := if t2 == TAG_UID then store.memUid st se (arena.readUidType p2) (arena.readUidEid p2)
               else anyMemUid arena store st se p2 (arena.setCount p2) 0
      .next { pc := pc+1, sp := sp-1, tags := tags.set! (sp-2) TAG_BOOL, pays := pays.set! (sp-2) (if b then 1 else 0), arena }
    | .setcon =>
      let te := tags.get! (sp-1); let peRaw := pays[sp-1]!
      let rs := (pays[sp-2]!).toUInt32
      let (ar, pe) := ensureRef arena te peRaw
      if ar.fits then
        match setMem (ar.size * ar.size + 1) ar pe te rs (ar.setCount rs) 0 with
        | .outOfFuel => .halt .outOfFuel ar
        | b => .next { pc := pc+1, sp := sp-1, tags := tags.set! (sp-2) TAG_BOOL, pays := pays.set! (sp-2) (if b == .yes then 1 else 0), arena := ar }
      else .halt .outOfMemory ar
    | .setall =>
      let rb := (pays[sp-1]!).toUInt32; let ra := (pays[sp-2]!).toUInt32
      match setSubset (arena.size * arena.size + 1) arena rb (arena.setCount rb) ra (arena.setCount ra) 0 with
      | .outOfFuel => .halt .outOfFuel arena
      | b => .next { pc := pc+1, sp := sp-1, tags := tags.set! (sp-2) TAG_BOOL, pays := pays.set! (sp-2) (if b == .yes then 1 else 0), arena }
    | .setany =>
      let rb := (pays[sp-1]!).toUInt32; let ra := (pays[sp-2]!).toUInt32
      match anyInSet (arena.size * arena.size + 1) arena rb (arena.setCount rb) ra (arena.setCount ra) 0 with
      | .outOfFuel => .halt .outOfFuel arena
      | b => .next { pc := pc+1, sp := sp-1, tags := tags.set! (sp-2) TAG_BOOL, pays := pays.set! (sp-2) (if b == .yes then 1 else 0), arena }
    | .hastag =>
      let rt := (pays[sp-1]!).toUInt32; let ru := (pays[sp-2]!).toUInt32
      let b := store.hasTag (arena.readUidType ru) (arena.readUidEid ru) (arena.readStr rt)
      .next { pc := pc+1, sp := sp-1, tags := tags.set! (sp-2) TAG_BOOL, pays := pays.set! (sp-2) (if b then 1 else 0), arena }
    | .gettag =>
      let rt := (pays[sp-1]!).toUInt32; let ru := (pays[sp-2]!).toUInt32
      let ty := arena.readUidType ru; let eid := arena.readUidEid ru; let tag := arena.readStr rt
      if !(store.exists? ty eid) then .halt (.err .entityDoesNotExist) arena
      else match store.tagRef? ty eid tag with
        | some sr =>
          let st := store.arena.tag sr
          if st == TAG_BOOL then
            .next { pc := pc+1, sp := sp-1, tags := tags.set! (sp-2) TAG_BOOL, pays := pays.set! (sp-2) (if store.arena.readBool sr then 1 else 0), arena }
          else if isNum st then
            .next { pc := pc+1, sp := sp-1, tags := tags.set! (sp-2) st, pays := pays.set! (sp-2) (store.arena.readInt sr).toUInt64, arena }
          else
            match copyValue (store.arena.size * store.arena.size + 1) store.arena sr arena with
            | some (a, r) =>
              if a.fits then
                .next { pc := pc+1, sp := sp-1, tags := tags.set! (sp-2) st, pays := pays.set! (sp-2) r.toUInt64, arena := a }
              else .halt .outOfMemory a
            | none => .halt .outOfFuel default
        | none => .halt (.err .tagDoesNotExist) arena
    | .getatr a _ =>
      let tb := tags.get! (sp-1); let pb := (pays[sp-1]!).toUInt32
      if tb == TAG_REC then
        match recFind arena pb (arena.recCount pb) a 0 with
        | some v =>
          let (t, p) := cellFromRef arena v
          .next { pc := pc+1, sp, tags := tags.set! (sp-1) t, pays := pays.set! (sp-1) p, arena }
        | none => .halt (.err .attrDoesNotExist) arena
      else if tb == TAG_UID then
        let ty := arena.readUidType pb; let eid := arena.readUidEid pb
        if !(store.exists? ty eid) then .halt (.err .entityDoesNotExist) arena
        else match store.attrRef? ty eid a with
          | some sr =>
            let st := store.arena.tag sr
            if st == TAG_BOOL then
              .next { pc := pc+1, sp, tags := tags.set! (sp-1) TAG_BOOL, pays := pays.set! (sp-1) (if store.arena.readBool sr then 1 else 0), arena }
            else if isNum st then
              .next { pc := pc+1, sp, tags := tags.set! (sp-1) st, pays := pays.set! (sp-1) (store.arena.readInt sr).toUInt64, arena }
            else
              match copyValue (store.arena.size * store.arena.size + 1) store.arena sr arena with
              | some (a2, r) =>
                if a2.fits then
                  .next { pc := pc+1, sp, tags := tags.set! (sp-1) st, pays := pays.set! (sp-1) r.toUInt64, arena := a2 }
                else .halt .outOfMemory a2
              | none => .halt .outOfFuel default
          | none => .halt (.err .attrDoesNotExist) arena
      else .halt (.err .typeError) arena
    | .hasatr a =>
      let tb := tags.get! (sp-1); let pb := (pays[sp-1]!).toUInt32
      if tb == TAG_REC then
        let b := (recFind arena pb (arena.recCount pb) a 0).isSome
        .next { pc := pc+1, sp, tags := tags.set! (sp-1) TAG_BOOL, pays := pays.set! (sp-1) (if b then 1 else 0), arena }
      else if tb == TAG_UID then
        let b := store.hasAttr (arena.readUidType pb) (arena.readUidEid pb) a
        .next { pc := pc+1, sp, tags := tags.set! (sp-1) TAG_BOOL, pays := pays.set! (sp-1) (if b then 1 else 0), arena }
      else .halt (.err .typeError) arena
    | .hasatc a as =>
      let tb := tags.get! (sp-1); let pb := (pays[sp-1]!).toUInt32
      let b := hasAttrChainP arena store tb pb (a :: as)
      .next { pc := pc+1, sp, tags := tags.set! (sp-1) TAG_BOOL, pays := pays.set! (sp-1) (if b then 1 else 0), arena }
    | .mkset_ n =>
      let (a, refs) := collectRefsP arena tags pays (sp - n) n []
      match dedupRefs (a.size * a.size + 1) a refs with
      | none => if a.fits then .halt .outOfFuel a else .halt .outOfMemory a
      | some refs =>
        let (a2, r) := a.pushSet refs
        if a2.fits then
          .next { pc := pc+1, sp := sp-n+1, tags := tags.set! (sp-n) TAG_SET, pays := pays.set! (sp-n) r.toUInt64, arena := a2 }
        else .halt .outOfMemory a2
    | .mkrec_ keys =>
      let n := keys.length
      let (a, fields) := buildRecFieldsP arena tags pays keys (sp - n)
      let (a2, r) := a.pushRec fields
      if a2.fits then
        .next { pc := pc+1, sp := sp-n+1, tags := tags.set! (sp-n) TAG_REC, pays := pays.set! (sp-n) r.toUInt64, arena := a2 }
      else .halt .outOfMemory a2
    | .dtoffs =>
      let d := (pays[sp-1]!).toInt64; let dt := (pays[sp-2]!).toInt64
      match dt.add? d with
      | some r => .next { pc := pc+1, sp := sp-1, tags := tags.set! (sp-2) TAG_DT, pays := pays.set! (sp-2) r.toUInt64, arena }
      | none => .halt (.err .extensionError) arena
    | .dtsinc =>
      let d2 := (pays[sp-1]!).toInt64; let d1 := (pays[sp-2]!).toInt64
      match d1.sub? d2 with
      | some r => .next { pc := pc+1, sp := sp-1, tags := tags.set! (sp-2) TAG_DUR, pays := pays.set! (sp-2) r.toUInt64, arena }
      | none => .halt (.err .extensionError) arena
    | .declss =>
      let j := (pays[sp-1]!).toInt64; let i := (pays[sp-2]!).toInt64
      .next { pc := pc+1, sp := sp-1, tags := tags.set! (sp-2) TAG_BOOL, pays := pays.set! (sp-2) (if i < j then 1 else 0), arena }
    | .decleq =>
      let j := (pays[sp-1]!).toInt64; let i := (pays[sp-2]!).toInt64
      .next { pc := pc+1, sp := sp-1, tags := tags.set! (sp-2) TAG_BOOL, pays := pays.set! (sp-2) (if i ≤ j then 1 else 0), arena }
    | .decgtr =>
      let j := (pays[sp-1]!).toInt64; let i := (pays[sp-2]!).toInt64
      .next { pc := pc+1, sp := sp-1, tags := tags.set! (sp-2) TAG_BOOL, pays := pays.set! (sp-2) (if i > j then 1 else 0), arena }
    | .decgeq =>
      let j := (pays[sp-1]!).toInt64; let i := (pays[sp-2]!).toInt64
      .next { pc := pc+1, sp := sp-1, tags := tags.set! (sp-2) TAG_BOOL, pays := pays.set! (sp-2) (if i ≥ j then 1 else 0), arena }
    | .dumsec => .next { pc := pc+1, sp, tags := tags.set! (sp-1) TAG_INT, pays, arena }
    | .dusecs => .next { pc := pc+1, sp, tags := tags.set! (sp-1) TAG_INT, pays := pays.set! (sp-1) ((pays[sp-1]!).toInt64 / 1000).toUInt64, arena }
    | .dumins => .next { pc := pc+1, sp, tags := tags.set! (sp-1) TAG_INT, pays := pays.set! (sp-1) ((pays[sp-1]!).toInt64 / 60000).toUInt64, arena }
    | .duhour => .next { pc := pc+1, sp, tags := tags.set! (sp-1) TAG_INT, pays := pays.set! (sp-1) ((pays[sp-1]!).toInt64 / 3600000).toUInt64, arena }
    | .dudays => .next { pc := pc+1, sp, tags := tags.set! (sp-1) TAG_INT, pays := pays.set! (sp-1) ((pays[sp-1]!).toInt64 / 86400000).toUInt64, arena }
    | .dttime => .next { pc := pc+1, sp, tags := tags.set! (sp-1) TAG_DUR, pays := pays.set! (sp-1) (timeOfDay (pays[sp-1]!).toInt64).toUInt64, arena }
    | .dtdate =>
      match dateFloor? (pays[sp-1]!).toInt64 with
      | some r => .next { pc := pc+1, sp, tags, pays := pays.set! (sp-1) r.toUInt64, arena }
      | none => .halt (.err .extensionError) arena
    | .ipisv4 =>
      let b := !arena.ipIsV6 (pays[sp-1]!).toUInt32
      .next { pc := pc+1, sp, tags := tags.set! (sp-1) TAG_BOOL, pays := pays.set! (sp-1) (if b then 1 else 0), arena }
    | .ipisv6 =>
      let b := arena.ipIsV6 (pays[sp-1]!).toUInt32
      .next { pc := pc+1, sp, tags := tags.set! (sp-1) TAG_BOOL, pays := pays.set! (sp-1) (if b then 1 else 0), arena }
    | .iploop =>
      let b := ipIsLoopback arena (pays[sp-1]!).toUInt32
      .next { pc := pc+1, sp, tags := tags.set! (sp-1) TAG_BOOL, pays := pays.set! (sp-1) (if b then 1 else 0), arena }
    | .ipmcst =>
      let b := ipIsMulticast arena (pays[sp-1]!).toUInt32
      .next { pc := pc+1, sp, tags := tags.set! (sp-1) TAG_BOOL, pays := pays.set! (sp-1) (if b then 1 else 0), arena }
    | .iprnge n =>
      let b := ipInRangeAny arena (pays[sp-n]!).toUInt32 pays (sp-n+1) (n-1)
      .next { pc := pc+1, sp := sp-n+1, tags := tags.set! (sp-n) TAG_BOOL, pays := pays.set! (sp-n) (if b then 1 else 0), arena }
    | .errhlt e => .halt (.err e) arena
    | .dupcel k =>
      .next { pc := pc+1, sp := sp+1, tags := tags.set! sp (tags.get! (sp-1-k)), pays := pays.set! sp pays[sp-1-k]!, arena }
    | .nipcel =>
      .next { pc := pc+1, sp := sp-1, tags := tags.set! (sp-2) (tags.get! (sp-1)), pays := pays.set! (sp-2) pays[sp-1]!, arena }
    | .retval => .halt (.ok (tags.get! (sp-1)) (pays[sp-1]!)) arena
    -- the program-structure instructions are `pstepInstr`'s
    | .setres _ | .seterr _ | .trybeg _ | .tryend | .pickst _ | .haltpg => .halt .fault arena

/-! ### Programs

The VM's state on a program: the configuration of `stepInstr`, the result
slots, the error handler (`hnd = 0` for none, `t + 1` for the target `t`, with
the stack height `hsp`), and the status of the last caught error. -/

public structure PConfig where
  core : Config
  /-- The literal arena the run started from; the arena goes back to it when
      nothing on the stack refers to the rest. -/
  seed : Arena
  res  : Array UInt8
  hnd  : Nat
  hsp  : Nat
  err  : UInt8
deriving Inhabited

/-- Result of one program step. -/
public inductive PStepOut where
  | next (c : PConfig)
  | halt (o : POutcome) (arena : Arena)
deriving Inhabited

/-- The result of an expression-level instruction at `c`: a Cedar error goes to
    the handler, if one is installed at a height not above the stack: the run
    continues at the target with the stack at that height and the arena of
    before the instruction. -/
public def catchErr (c : PConfig) : StepOut → PStepOut
  | .next cc' => .next { c with core := cc' }
  | .halt (.err e) a =>
    if c.hnd != 0 && c.hsp ≤ c.core.sp then
      .next { core := { c.core with pc := c.hnd - 1, sp := c.hsp,
                                    arena := if c.hsp == 0 then c.seed else c.core.arena },
              seed := c.seed, res := c.res, hnd := 0, hsp := 0, err := errStatus e }
    else .halt (.err e) a
  | .halt o a => .halt o a

/-- One instruction of a program. The program-structure instructions act on
    the result slots, the handler and the stack; every other instruction is
    `stepInstr`, and a Cedar error it raises goes to the handler, if one is
    installed at a height not above the stack: the run continues at the target
    with the stack at that height and the arena of before the instruction, or
    the seed arena if that height is 0. `tryend` on an empty stack also goes
    back to the seed arena. -/
public def pstepInstr (env : SemEnv) (c : PConfig) (instr : PInstr) : PStepOut :=
  let cc := c.core
  match instr with
  | .setres k =>
    .next { c with core := { cc with pc := cc.pc + 1, sp := cc.sp - 1 },
                   res := c.res.set! k (if cc.pays[cc.sp - 1]! != 0 then 1 else 0) }
  | .seterr k => .next { c with core := { cc with pc := cc.pc + 1 }, res := c.res.set! k c.err }
  | .trybeg t => .next { c with core := { cc with pc := cc.pc + 1 }, hnd := t + 1, hsp := cc.sp }
  | .tryend =>
    .next { c with core := { cc with pc := cc.pc + 1, arena := if cc.sp == 0 then c.seed else cc.arena },
                   hnd := 0, hsp := 0 }
  | .pickst d =>
    let tags := cc.tags.set! cc.sp (cc.tags.get! d)
    let pays := cc.pays.set! cc.sp cc.pays[d]!
    .next { c with core := { cc with pc := cc.pc + 1, sp := cc.sp + 1, tags, pays } }
  | .haltpg => .halt (.done c.res) cc.arena
  | i => catchErr c (stepInstr env cc i)

/-- One step: fetch the instruction at `pc` and run it; running off the program
    is a fault. -/
public def pstep (env : SemEnv) (c : PConfig) : PStepOut :=
  match env.prog[c.core.pc]? with
  | none => .halt .fault c.core.arena
  | some instr => pstepInstr env c instr

/-- Iterate `pstep` for at most `fuel` instructions. Fuel exhaustion halts with
    `.outOfFuel`, as `go`'s `fuel = 0` case. -/
public def pexec (fuel : Nat) (env : SemEnv) (c : PConfig) : POutcome × Arena :=
  match fuel with
  | 0 => (.outOfFuel, c.core.arena)
  | fuel+1 =>
    match pstep env c with
    | .next c' => pexec fuel env c'
    | .halt o arena => (o, arena)

/-- The initial configuration of `runProgFull`. -/
public def PConfig.init (prog : PProgram) (nres : Nat) (seed : Arena) : PConfig :=
  let cap := stackCap prog
  { core := { pc := 0, sp := 0, tags := ByteArray.mk (Array.replicate cap 0),
              pays := Array.replicate cap 0, arena := seed },
    seed, res := Array.replicate nres 0, hnd := 0, hsp := 0, err := 0 }

/-- Run a program under the semantics, mirroring `runProgFull`. -/
public def semRunProg (prog : PProgram) (nres : Nat) (req : Request) (store : Store) (seed : Arena) :
    POutcome × Arena :=
  if seed.fits && withinLimits prog seed then pexec (fuelBound prog) { prog, req, store } (PConfig.init prog nres seed)
  else (.outOfMemory, seed)

end Cedarx.Packed
