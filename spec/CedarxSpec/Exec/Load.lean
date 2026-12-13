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
  CedarxSpec.Exec.Load — wire the compiler output to the packed
  VM. Translate the inductive `Instr`/`Lit` output of `Cedarx.
  compile` into the packed `PInstr` program plus a seeded packed arena, then run.

  The compiler interns string/UID literals into a table and emits
  `pushStr i` / `pushUid i` referencing table index `i`. Here each table
  literal is written into a fresh packed `Arena`; the recorded packed `Ref`
  replaces the index in the emitted `pushRef`.

  This module is executable path only. The `ValidAt` facts about `seedLits` live
  in `Thm/VM/SeedWF.lean`; the differential oracle against the Cedar spec lives in
  `Tests/Differential.lean`.
-/
module

public import CedarxSpec.Exec.Bytecode
public import CedarxSpec.Exec.VM

namespace Cedarx.Packed

open Cedar.Spec
open Cedarx   -- the inductive Compiler/Instr/Lit live here

/-- Seed a literal list into the arena left to right, appending each literal's
    packed `Ref` to `refs`. This is the structurally-recursive form of the
    `seedLits` do-loop: `push`-ing left to right onto `refs` yields the same
    array as this tail fold. -/
public def seedLitsList (a : Arena) (refs : Array Ref) : List Lit → Arena × Array Ref
  | []              => (a, refs)
  | .str s :: ls    =>
      let (a, r) := a.pushStr s
      seedLitsList a (refs.push r) ls
  | .uid u :: ls =>
      let (a, r) := a.pushUid (encName u.ty) u.eid
      seedLitsList a (refs.push r) ls
  | .ip net :: ls =>
      let (a, r) := a.pushIpNet net
      seedLitsList a (refs.push r) ls

/-- Seed the compiler literal table into a fresh packed arena, returning the
    arena and an array mapping literal index → packed `Ref`. -/
public def seedLits (lits : Array Lit) : Arena × Array Ref := seedLitsList {} #[] lits.toList

/-- Record literal keys with every repeated key replaced by `none`, so the VM
    keeps the first binding of a key, as `Map.make` does. All values are still
    evaluated (and popped). `seen` holds the keys already kept. -/
public def keepFirst (seen : List String) : List String → List (Option String)
  | [] => []
  | k :: ks => if seen.contains k then none :: keepFirst seen ks else some k :: keepFirst (k :: seen) ks

/-- Translate one inductive `Instr` into a packed `PInstr`, using `litRefs` to
    resolve literal arena references. -/
public def toPInstr (litRefs : Array Ref) : Instr → PInstr
  | .pushBool b     => .pshbol b
  | .pushInt i      => .pshint i
  | .pushNum k i    => .pshnum k.tag i
  | .pushStr l      => .pshref TAG_STR (litRefs[l]!)
  | .pushUid l      => .pshref TAG_UID (litRefs[l]!)
  | .pushIp l       => .pshref TAG_IP (litRefs[l]!)
  | .loadVar v      => .ldvar_ v
  | .jmp t          => .jmpalw t
  | .jmpIfFalse t   => .jmpfal t
  | .jmpIfTrue t    => .jmptru t
  | .jmpAct v tbl d => .jmpact v (tbl.map fun (l, t) => (litRefs[l]!, t)) d
  | .not            => .notbol
  | .neg            => .negint
  | .isEmpty        => .isempt
  | .isType ety     => .istype (encName ety)
  | .like p         => .strlik p
  | .eq             => .eqcell
  | .less           => .lssint
  | .lessEq         => .leqint
  | .add            => .addint
  | .sub            => .subint
  | .mul            => .mulint
  | .mem            => .inuids
  | .contains       => .setcon
  | .containsAll    => .setall
  | .containsAny    => .setany
  | .hasTag         => .hastag
  | .getTag         => .gettag
  | .getAttr a h    => .getatr a h.word
  | .hasAttr a      => .hasatr a
  | .hasAttrs a as  => .hasatc a as
  | .mkSet n        => .mkset_ n
  | .mkRecord keys  => .mkrec_ (keepFirst [] keys)
  | .ext .offset        => .dtoffs
  | .ext .durationSince => .dtsinc
  | .ext .decimalLt     => .declss
  | .ext .decimalLe     => .decleq
  | .ext .decimalGt     => .decgtr
  | .ext .decimalGe     => .decgeq
  | .ext .toMilliseconds => .dumsec
  | .ext .toSeconds     => .dusecs
  | .ext .toMinutes     => .dumins
  | .ext .toHours       => .duhour
  | .ext .toDays        => .dudays
  | .ext .toTime        => .dttime
  | .ext .toDate        => .dtdate
  | .ext .isIpv4        => .ipisv4
  | .ext .isIpv6        => .ipisv6
  | .ext .isLoopback    => .iploop
  | .ext .isMulticast   => .ipmcst
  | .ext (.isInRange n) => .iprnge n
  | .raise e        => .errhlt e
  | .dup k          => .dupcel k
  | .nip            => .nipcel
  | .ret            => .retval
  | .setRes k       => .setres k
  | .setErr k       => .seterr k
  | .tryBeg t       => .trybeg t
  | .tryEnd         => .tryend
  | .pick d         => .pickst d
  | .halt           => .haltpg

/-- Translate a full compiled program to a packed program + seeded arena. -/
public def toPacked (c : Compiled) : PProgram × Arena :=
  let (arena, litRefs) := seedLits c.lits
  (c.instrs.map (toPInstr litRefs), arena)

/-- Translate an assembled program (`CedarcSpec/Exec/Assemble.lean`) to a packed program +
    seeded arena. -/
public def toPackedProg (c : CompiledProg) : PProgram × Arena :=
  let (arena, litRefs) := seedLits c.lits
  (c.instrs.map (toPInstr litRefs), arena)

end Cedarx.Packed
