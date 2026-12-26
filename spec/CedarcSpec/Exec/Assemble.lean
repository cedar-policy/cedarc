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
  CedarcSpec.Exec.Assemble — the assembler: structured code
  (`Exec/IR.lean`) to flat bytecode (`CedarxSpec/Exec/Bytecode.lean`).

  `asm lits base c` returns the instructions of `c` assuming the first one sits
  at index `base`, and the literal table extended with the literals `c` uses.
  Control flow lowers to forward jumps:

    cond t e      jmpIfFalse E; t; jmp End; E: e; End:
    uidIn v [a₁, …, aₙ] t e
                  jmpAct v [a₁ ↦ T, …, aₙ ↦ T] ++ tbl, d; T: t; jmp End; E: e; End:
                  (with no head of its own on e, if e is a uidIn on v)
    handle b h    tryBeg H; b; tryEnd; jmp End; H: h; End:
    guard m t     m; jmpIfFalse End; t; End:
    typeIs v T t e
                  loadVar v; isType T; jmpIfFalse E; t; jmp End; E: e; End:

  The `els` branch `e` of a `uidIn` on `v` is assembled with no head of its own
  (`asmX`) if it is itself a `uidIn` on `v`, as in a dispatch on classes of
  actions or a chain on the principal's UID (`uidChain`): its body follows and
  its table and default join the head's. Otherwise `e` has its head (if any)
  and `d := E`. A dispatch on `n` classes is then one `jmpAct` and the `n`
  bodies, each with its `jmp End`. The Rust VM runs it as a
  binary search on the UIDs (`exec::jmp_act`): the table has each UID once and
  is sorted in the key order of the store's index (`canonTbl`, `keyView`),
  which Rust checks when it loads the program.

  Expressions are compiled by `compileExpr` (`Exec/Compiler.lean`). The
  assembler does not know what the code means; its correctness
  (`Thm/Program/Assemble.lean`) says the program machine runs the instructions
  as `Code.exec` says, for every code whose expressions are compiled correctly.
-/
module

public import CedarcSpec.Exec.IR
public import CedarcSpec.Exec.Compiler
public import CedarxSpec.Exec.Arena

open Cedarx

namespace Cedarc.IR
open Cedar.Spec

/-- Intern the UIDs `us`, in order, and return their references. -/
public def internUids (lits : Array Lit) : List EntityUID → Array Lit × List Nat
  | [] => (lits, [])
  | u :: us =>
    let (lits, r) := internLitA lits (.uid u)
    let (lits, rs) := internUids lits us
    (lits, r :: rs)

/-! ### Tables of `jmpAct` -/

/-- The key bytes of a UID: its bytes in the arena after the tag
    (`Arena.pushUid`: `[u32 len][type][u32 len][eid]`, the type as `encName`),
    which the Rust VM compares (`mem::uid_key`). -/
public def uidKey (u : EntityUID) : List UInt8 :=
  let tb := (Packed.encName u.ty).toUTF8
  let eb := u.eid.toUTF8
  (Packed.pushBytes (Packed.pushU32 (Packed.pushBytes (Packed.pushU32 ByteArray.empty
    tb.size.toUInt32) tb) eb.size.toUInt32) eb).data.toList

/-- The little-endian `u64` of the first 8 bytes of `l`, as a number. -/
public def le64 (l : List UInt8) : Nat :=
  (l.take 8).foldr (fun b n => b.toNat + 256 * n) 0

/-- The full 8-byte words of `l`, little-endian (`index::words_cmp`). -/
public def words64 (l : List UInt8) : List Nat :=
  if 8 ≤ l.length then le64 l :: words64 (l.drop 8) else []
termination_by l.length
decreasing_by simp only [List.length_drop]; omega

/-- The view of a key the index compares (`index::key_cmp`, and `kview` in
    `cedarx/verif/CedarxProofs/Index.lean`): its fingerprint (the `u64` of its
    last 8 bytes, 0 if it has fewer), its length, then its full words. -/
public def keyView (l : List UInt8) : List Nat :=
  (if 8 ≤ l.length then le64 (l.drop (l.length - 8)) else 0) :: l.length :: words64 l

/-- Lexicographic order of lists of numbers, a prefix first. -/
public def natsLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && natsLe as bs)

/-- The UID of the literal of a table entry. -/
public def entryUid (lits : Array Lit) (e : Nat × Nat) : Option EntityUID :=
  match lits[e.1]? with
  | some (.uid u) => some u
  | _ => none

/-- The entries of `es` whose UID is not in `seen` or an earlier entry. -/
public def firstEntries (lits : Array Lit) : List EntityUID → List (Nat × Nat) → List (Nat × Nat)
  | _, [] => []
  | seen, e :: es =>
    match entryUid lits e with
    | some u => if u ∈ seen then firstEntries lits seen es else e :: firstEntries lits (u :: seen) es
    | none => e :: firstEntries lits seen es

/-- The sort key of an entry. -/
public def entryKey (lits : Array Lit) (e : Nat × Nat) : List UInt8 :=
  match entryUid lits e with
  | some u => uidKey u
  | none => []

/-- The table of a `jmpAct`, as the Rust VM loads it: the first entry of each
    UID, sorted in the key order of the index (`keyView`). Only a table of UID literals is changed, and on
    it the first entry that matches is the only one (`Thm/Program/Assemble.lean`,
    `actTarget_canonTbl`). -/
public def canonTbl (lits : Array Lit) (tbl : List (Nat × Nat)) : List (Nat × Nat) :=
  if tbl.all (fun e => (entryUid lits e).isSome) then
    (firstEntries lits [] tbl).mergeSort fun x y =>
      natsLe (keyView (entryKey lits x)) (keyView (entryKey lits y))
  else tbl

/-- `1` if `c` assembles to a `jmpAct` and its body (`c` is a `uidIn`),
    `0` otherwise. -/
public def headLen : Code → Nat
  | .uidIn .. => 1
  | _ => 0

/-- The variable a `uidIn` dispatches on. The `els` branch of a `uidIn` joins
    the table of its head if it is a `uidIn` on the same variable. -/
public def headVar : Code → Option Var
  | .uidIn v .. => some v
  | _ => none

/-- The code of `c` from its body, table and default: a `jmpAct` on the table
    in front of the body if `c` is a `uidIn`, the body otherwise. -/
public def withHead (lits : Array Lit) (c : Code) (tbl : List (Nat × Nat)) (d : Nat)
    (body : List Instr) : List Instr :=
  match c with
  | .uidIn v .. => .jmpAct v (canonTbl lits tbl) d :: body
  | _ => body

/-- The body of `c` from index `b`, threading the literal table, with the table
    and the default of its head. For an `actionIn`, the body is
    `T: t; jmp End; E: e` without the head, and the `els` branch is assembled
    by `asmX` too: if it is itself an `actionIn`, its body follows with no head
    of its own and its table and default are merged in. For any other code the
    body is the whole code, the table is empty and the default is `b`. -/
public def asmX (lits : Array Lit) (b : Nat) :
    Code → CompileM (Array Lit × List (Nat × Nat) × Nat × List Instr)
  | .expr m => do
    let (lits, ci) ← compileExpr lits b m
    .ok (lits, [], b, ci)
  | .actionEq uid =>
    let (lits, r) := internLitA lits (.uid uid)
    .ok (lits, [], b, [.loadVar .action, .pushUid r, .eq])
  | .uidIn v us t e => do
    let ur := internUids lits us
    let (lits, tt, td, tb) ← asmX ur.1 (b + headLen t) t
    let ti := withHead lits t tt td tb
    let le := b + ti.length + 1
    if headVar e == some v then
      let (lits, et, ed, eb) ← asmX lits le e
      .ok (lits, ur.2.map (·, b) ++ et, ed, ti ++ [.jmp (le + eb.length)] ++ eb)
    else
      let (lits, et, ed, eb) ← asmX lits (le + headLen e) e
      let ei := withHead lits e et ed eb
      .ok (lits, ur.2.map (·, b), le, ti ++ [.jmp (le + ei.length)] ++ ei)
  | .typeIs v ety t e => do
    let (lits, tt, td, tb) ← asmX lits (b + 3 + headLen t) t
    let ti := withHead lits t tt td tb
    let le := b + 3 + ti.length + 1
    let (lits, et, ed, eb) ← asmX lits (le + headLen e) e
    let ei := withHead lits e et ed eb
    .ok (lits, [], b,
      [.loadVar v, .isType ety, .jmpIfFalse le] ++ ti ++ [.jmp (le + ei.length)] ++ ei)
  | .guard m t => do
    let (lits, ci) ← compileExpr lits b m
    let (lits, tt, td, tb) ← asmX lits (b + ci.length + 1 + headLen t) t
    let ti := withHead lits t tt td tb
    .ok (lits, [], b, ci ++ [.jmpIfFalse (b + ci.length + 1 + ti.length)] ++ ti)
  | .lit v => .ok (lits, [], b, [.pushBool v])
  | .pick d => .ok (lits, [], b, [.pick d])
  | .setRes k => .ok (lits, [], b, [.setRes k])
  | .setErr k => .ok (lits, [], b, [.setErr k])
  | .seq x y => do
    let (lits, xt, xd, xb) ← asmX lits (b + headLen x) x
    let xi := withHead lits x xt xd xb
    let (lits, yt, yd, yb) ← asmX lits (b + xi.length + headLen y) y
    .ok (lits, [], b, xi ++ withHead lits y yt yd yb)
  | .cond t e => do
    let (lits, tt, td, tb) ← asmX lits (b + 1 + headLen t) t
    let ti := withHead lits t tt td tb
    let le := b + 1 + ti.length + 1
    let (lits, et, ed, eb) ← asmX lits (le + headLen e) e
    let ei := withHead lits e et ed eb
    .ok (lits, [], b, [.jmpIfFalse le] ++ ti ++ [.jmp (le + ei.length)] ++ ei)
  | .handle x h => do
    let (lits, xt, xd, xb) ← asmX lits (b + 1 + headLen x) x
    let xi := withHead lits x xt xd xb
    let lh := b + 1 + xi.length + 2
    let (lits, ht, hd, hb) ← asmX lits (lh + headLen h) h
    let hi := withHead lits h ht hd hb
    .ok (lits, [], b, [.tryBeg lh] ++ xi ++ [.tryEnd, .jmp (lh + hi.length)] ++ hi)
  | .halt => .ok (lits, [], b, [.halt])
  | .skip => .ok (lits, [], b, [])

/-- The instructions of `c` from index `base`, threading the literal table. -/
public def asm (lits : Array Lit) (base : Nat) (c : Code) : CompileM (Array Lit × List Instr) := do
  let (lits, tbl, d, body) ← asmX lits (base + headLen c) c
  .ok (lits, withHead lits c tbl d body)

/-- Assemble a program with `nres` result slots, from an empty literal table. -/
public def assemble (nres : Nat) (c : Code) : CompileM CompiledProg := do
  let (lits, code) ← asm #[] 0 c
  .ok { instrs := code.toArray, lits, nres }

end Cedarc.IR