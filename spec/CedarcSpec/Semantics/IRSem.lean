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
  CedarcSpec.Semantics.IRSem — the meaning of structured code
  (`Exec/IR.lean`): a big-step semantics over Cedar values.

  `c.exec req es inTry f` runs `c` on the frame `f` (a stack of erased values,
  the result slots, and the status of the last caught error). It ends normally
  with a new frame, or exits:

  * `err e f'`: the Cedar error `e` was raised, with `f'` the frame at that
    point (its stack without the operands of the code that raised it);
  * `halt res`: `halt` ran;
  * `fault`: the code is stuck (a wrong operand, a slot out of range, a
    `typeError`, nested handlers). A fault of the code is not a promise about
    the machine (`Thm/Program/Assemble.lean`).

  `inTry` says whether a handler is installed; handlers do not nest. A handler
  catches `err e f'` and runs on the stack of `f'` dropped to the height at
  which it was installed, which is what the machine does.

  `stat` is the status a result slot holds for a Cedar expression.
-/
module

public import CedarcSpec.Exec.IR
public import CedarxSpec.Semantics.InstrSem

open Cedarx

namespace Cedarc.IR
open Cedar.Spec
open Cedarx.InstrSem

/-- The state structured code works on. -/
public structure Frame where
  stack : List Value
  res   : Array UInt8
  err   : UInt8

/-- How a run of structured code ends other than normally. -/
public inductive Exit where
  | err (e : Error) (f : Frame)
  | halt (res : Array UInt8)
  | fault

/-- Push `v`. -/
public def Frame.push (f : Frame) (v : Value) : Frame := { f with stack := v :: f.stack }

/-- The entity a request variable holds: the principal, the action or the
    resource. -/
public abbrev entityVar (req : Request) (v : Var) : Option EntityUID := varUid req v

/-- Run `c` on `f`. -/
@[expose] public def Code.exec (req : Request) (es : Entities) : Bool → Code → Frame → Except Exit Frame
  | _, .expr m, f =>
    match evaluate m.untyped req es with
    | .ok v => .ok (f.push (erase v))
    | .error .typeError => .error .fault
    | .error e => .error (.err e f)
  | _, .actionEq uid, f => .ok (f.push (.prim (.bool (req.action == uid))))
  | t, .uidIn v uids thn els, f =>
    match entityVar req v with
    | some u => if uids.contains u then thn.exec req es t f else els.exec req es t f
    | none => .error .fault
  | t, .guard m thn, f =>
    match evaluate m.untyped req es with
    | .ok (.prim (.bool true)) => thn.exec req es t f
    | .ok (.prim (.bool false)) => .ok f
    | .ok _ => .error .fault
    | .error .typeError => .error .fault
    | .error e => .error (.err e f)
  | t, .typeIs v ety thn els, f =>
    match entityVar req v with
    | some u => if ety == u.ty then thn.exec req es t f else els.exec req es t f
    | none => .error .fault
  | _, .lit b, f => .ok (f.push (.prim (.bool b)))
  | _, .pick d, f =>
    match f.stack.reverse[d]? with
    | some v => .ok (f.push v)
    | none   => .error .fault
  | _, .setRes k, f =>
    match f.stack with
    | .prim (.bool b) :: rest =>
      if k < f.res.size then .ok { f with stack := rest, res := f.res.set! k (if b then 1 else 0) }
      else .error .fault
    | _ => .error .fault
  | _, .setErr k, f =>
    if k < f.res.size then .ok { f with res := f.res.set! k f.err } else .error .fault
  | t, .seq a b, f =>
    match a.exec req es t f with
    | .ok f' => b.exec req es t f'
    | .error x => .error x
  | t, .cond thn els, f =>
    match f.stack with
    | .prim (.bool true) :: rest  => thn.exec req es t { f with stack := rest }
    | .prim (.bool false) :: rest => els.exec req es t { f with stack := rest }
    | _ => .error .fault
  | t, .handle body h, f =>
    if t then .error .fault else
    match body.exec req es true f with
    | .ok f' => .ok f'
    | .error (.err e fe) =>
      if f.stack.length ≤ fe.stack.length then
        h.exec req es false
          { stack := fe.stack.drop (fe.stack.length - f.stack.length), res := fe.res,
            err := errStatus e }
      else .error .fault
    | .error x => .error x
  | _, .halt, f => .error (.halt f.res)
  | _, .skip, f => .ok f

/-! ### Status -/

/-- The status of an expression on a request: `1` if it evaluates to `true`, `0`
    if to any other value, `errStatus e` if it raises `e`. -/
public def stat (x : Expr) (req : Request) (es : Entities) : UInt8 :=
  match evaluate x req es with
  | .ok (.prim (.bool true)) => 1
  | .ok _                    => 0
  | .error e                 => errStatus e

end Cedarc.IR