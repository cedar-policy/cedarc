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
  CedarzSpec.Exec.Term — the terms of the symbolic VM and their evaluation
  (docs/symbolic-vm-design.md §3).

  A stack cell of the symbolic VM is a `Term`. A concrete cell is `lit v`, with
  `v` an erased Cedar value (`InstrSem.erase`), the values the instruction set
  works on. The unknowns of the input are holes: `hole n`, and the two holes
  that carry part of their value, `uidh n ty` (a UID of type `ty`) and
  `orec n fs` (a record with at least the fields `fs`). `app o ts` is the
  operator `o` applied to terms; `fails o ts e` is the boolean "`o` on `ts`
  raises `e`", the condition of an error branch (§5).

  `Term.eval σ es` is the value of a term on a concrete input: `σ n` is the
  value of hole `n`, and `es` the entities the reads look up. An `app` whose
  operator raises evaluates to `default`: such a term is only read under the
  guard that it does not raise.

  First version: terms are trees compared structurally, not hash-consed in an
  arena (§3). Nothing here is proved.
-/
module

public import CedarxSpec.Exec.VM
public import CedarxSpec.Semantics.InstrSem

namespace Cedarz

open Cedar.Spec Cedar.Data
open Cedarx Cedarx.Packed

/-- The operators a term applies: the pure instructions of `PInstr` and the
    reads, plus `exists_`, the guard of `getatr`/`gettag` on an entity, which
    has no instruction. `mkset_`, `mkrec_` and `hasatc` are not operators: the
    VM builds `set`/`rec` terms and unfolds `hasatc` into `hasatr`/`getatr`. -/
public inductive Op where
  | notbol | negint | isempt
  | istype (ety : String)
  | strlik (p : Pattern)
  | eqcell | lssint | leqint | addint | subint | mulint
  | inuids | setcon | setall | setany
  | hastag | gettag
  | getatr (a : String)
  | hasatr (a : String)
  | exists_
  | ext (op : ExtOp)
deriving Repr, DecidableEq, Inhabited

public inductive Term where
  | lit (v : Value)
  | hole (n : Nat)
  | uidh (n : Nat) (ty : EntityType)
  | orec (n : Nat) (fs : List (String × Term))
  | record (fs : List (String × Term))
  | set (ts : List Term)
  | app (o : Op) (ts : List Term)
  | fails (o : Op) (ts : List Term) (e : Error)
  | ite (c t e : Term)
  | not (c : Term)
  | and (a b : Term)
  | or (a b : Term)
deriving Repr, Inhabited

mutual
/-- Structural equality. Each case matches the left term, then the right one,
    so that `Thm` proves `beq a b = true → a = b` case by case. -/
public def Term.beq : Term → Term → Bool
  | .lit v, b => match b with | .lit w => v == w | _ => false
  | .hole n, b => match b with | .hole m => n == m | _ => false
  | .uidh n t, b => match b with | .uidh m u => n == m && t == u | _ => false
  | .orec n fs, b => match b with | .orec m gs => n == m && Term.beqFields fs gs | _ => false
  | .record fs, b => match b with | .record gs => Term.beqFields fs gs | _ => false
  | .set ts, b => match b with | .set us => Term.beqList ts us | _ => false
  | .app o ts, b => match b with | .app p us => o == p && Term.beqList ts us | _ => false
  | .fails o ts e, b =>
    match b with | .fails p us f => o == p && Term.beqList ts us && e == f | _ => false
  | .ite a b c, d =>
    match d with | .ite x y z => Term.beq a x && Term.beq b y && Term.beq c z | _ => false
  | .not a, b => match b with | .not x => Term.beq a x | _ => false
  | .and a b, c => match c with | .and x y => Term.beq a x && Term.beq b y | _ => false
  | .or a b, c => match c with | .or x y => Term.beq a x && Term.beq b y | _ => false

public def Term.beqList : List Term → List Term → Bool
  | [], us => match us with | [] => true | _ => false
  | t :: ts, us => match us with | u :: us => Term.beq t u && Term.beqList ts us | _ => false

public def Term.beqFields : List (String × Term) → List (String × Term) → Bool
  | [], us => match us with | [] => true | _ => false
  | (k, t) :: ts, us =>
    match us with | (l, u) :: us => k == l && Term.beq t u && Term.beqFields ts us | _ => false
end

public instance : BEq Term := ⟨Term.beq⟩

namespace Term

@[inline] public def bool (b : Bool) : Term := .lit (.prim (.bool b))
@[inline] public def int (i : Int) : Term := .lit (.prim (.int (Int64.ofInt i)))

@[inline] public def asLit? : Term → Option Value
  | .lit v => some v
  | _ => none

@[inline] public def asBool? : Term → Option Bool
  | .lit (.prim (.bool b)) => some b
  | _ => none

@[inline] public def isLit : Term → Bool
  | .lit _ => true
  | _ => false

/-- The literal values of a list of terms, if they are all literals. -/
public def lits? : List Term → Option (List Value)
  | [] => some []
  | .lit v :: ts => (lits? ts).map (v :: ·)
  | _ => none

end Term

/-- The errors an operator can raise besides `typeError`, which a well-typed
    input never causes: the error branches of §5. -/
public def Op.errors : Op → List Error
  | .negint | .addint | .subint | .mulint => [.arithBoundsError]
  | .getatr _ => [.entityDoesNotExist, .attrDoesNotExist]
  | .gettag => [.entityDoesNotExist, .tagDoesNotExist]
  | .ext .offset | .ext .durationSince | .ext .toDate => [.extensionError]
  | _ => []

/-- The operators that read the entity store when their entity operand is a
    UID. On a record they are pure. -/
public def Op.readsStore : Op → Bool
  | .getatr _ | .hasatr _ | .hastag | .gettag | .inuids | .exists_ => true
  | _ => false

/-- An operator on erased values, as `InstrSem.exec1` runs the instruction:
    Cedar's own function, with the result erased. -/
public def evalOp (es : Entities) : Op → List Value → Result Value
  | .notbol, [v] => (apply₁ .not v).map InstrSem.erase
  | .negint, [v] => (apply₁ .neg v).map InstrSem.erase
  | .isempt, [v] => (apply₁ .isEmpty v).map InstrSem.erase
  | .istype s, [.prim (.entityUID u)] => .ok (.prim (.bool (encName u.ty == s)))
  | .strlik p, [v] => (apply₁ (.like p) v).map InstrSem.erase
  | .eqcell, [a, b] => (apply₂ .eq a b es).map InstrSem.erase
  | .lssint, [a, b] => (apply₂ .less a b es).map InstrSem.erase
  | .leqint, [a, b] => (apply₂ .lessEq a b es).map InstrSem.erase
  | .addint, [a, b] => (apply₂ .add a b es).map InstrSem.erase
  | .subint, [a, b] => (apply₂ .sub a b es).map InstrSem.erase
  | .mulint, [a, b] => (apply₂ .mul a b es).map InstrSem.erase
  | .inuids, [a, b] => (apply₂ .mem a b es).map InstrSem.erase
  | .setcon, [a, b] => (apply₂ .contains a b es).map InstrSem.erase
  | .setall, [a, b] => (apply₂ .containsAll a b es).map InstrSem.erase
  | .setany, [a, b] => (apply₂ .containsAny a b es).map InstrSem.erase
  | .hastag, [a, b] => (apply₂ .hasTag a b es).map InstrSem.erase
  | .gettag, [a, b] => (apply₂ .getTag a b es).map InstrSem.erase
  | .getatr a, [v] => (getAttr v a es).map InstrSem.erase
  | .hasatr a, [v] => (hasAttr v a es).map InstrSem.erase
  | .exists_, [.prim (.entityUID u)] => .ok (.prim (.bool (es.contains u)))
  | .ext op, vs => (InstrSem.extCall op vs).map InstrSem.erase
  | _, _ => .error .typeError

@[inline] public def valBool : Value → Bool
  | .prim (.bool b) => b
  | _ => false

mutual
/-- The value of a term, with `σ n` the value of hole `n`. -/
public def Term.eval (σ : Nat → Value) (es : Entities) : Term → Value
  | .lit v => v
  | .hole n => σ n
  | .uidh n _ => σ n
  | .orec n _ => σ n
  | .record fs => .record (Map.make (Term.evalFields σ es fs))
  | .set ts => .set (Set.make (Term.evalList σ es ts))
  | .app o ts =>
    match evalOp es o (Term.evalList σ es ts) with
    | .ok v => v
    | .error _ => default
  | .fails o ts e =>
    match evalOp es o (Term.evalList σ es ts) with
    | .error e' => .prim (.bool (e' == e))
    | .ok _ => .prim (.bool false)
  | .ite c t e => if valBool (Term.eval σ es c) then Term.eval σ es t else Term.eval σ es e
  | .not c => .prim (.bool (!valBool (Term.eval σ es c)))
  | .and a b => .prim (.bool (valBool (Term.eval σ es a) && valBool (Term.eval σ es b)))
  | .or a b => .prim (.bool (valBool (Term.eval σ es a) || valBool (Term.eval σ es b)))

public def Term.evalList (σ : Nat → Value) (es : Entities) : List Term → List Value
  | [] => []
  | t :: ts => Term.eval σ es t :: Term.evalList σ es ts

public def Term.evalFields (σ : Nat → Value) (es : Entities) :
    List (String × Term) → List (String × Value)
  | [] => []
  | (k, t) :: fs => (k, Term.eval σ es t) :: Term.evalFields σ es fs
end

/-! ### Literals of the program's arena

`pshref` pushes a literal seeded in the program's arena; the symbolic VM works
on Cedar values, so it reads them back. -/

/-- The inverse of `encName`: `::` is a `:` inside a component, `:/` ends a
    component. -/
public def decComps : List Char → String → List String → List String × String
  | [], cur, acc => (acc.reverse, cur)
  | ':' :: ':' :: cs, cur, acc => decComps cs (cur.push ':') acc
  | ':' :: '/' :: cs, cur, acc => decComps cs "" (cur :: acc)
  | c :: cs, cur, acc => decComps cs (cur.push c) acc

public def decName (s : String) : Name :=
  let (path, id) := decComps s.toList "" []
  { id, path }

open Cedar.Spec.Ext.IPAddr in
/-- The IP value of the packed fields `(v6, prefix, hi, lo)`, the inverse of
    `ipFields`. -/
public def ipOfFields (v6 : Bool) (pre : UInt8) (hi lo : UInt64) : Value :=
  if v6 then
    let c : CIDR V6_WIDTH :=
      { addr := BitVec.ofNat _ (hi.toNat * 2 ^ 64 + lo.toNat),
        pre := if pre.toNat < 128 then some (BitVec.ofNat _ pre.toNat) else none }
    .ext (.ipaddr (.V6 c))
  else
    let c : CIDR V4_WIDTH :=
      { addr := BitVec.ofNat _ lo.toNat,
        pre := if pre.toNat < 32 then some (BitVec.ofNat _ pre.toNat) else none }
    .ext (.ipaddr (.V4 c))

/-- The number of tag `t` and payload `i` that `pshnum` pushes: a decimal, a
    datetime or a duration. -/
public def numLit (t : UInt8) (i : Int64) : Option Value :=
  if t == TAG_DEC then some (.ext (.decimal i))
  else if t == TAG_DT then some (.ext (.datetime ⟨i⟩))
  else if t == TAG_DUR then some (.ext (.duration ⟨i⟩))
  else none

/-- The literal at `r` in a program's arena: a string, a UID or an IP. -/
public def litOfRef (a : Arena) (tag : UInt8) (r : Ref) : Option Value :=
  if tag == TAG_STR then some (.prim (.string (a.readStr r)))
  else if tag == TAG_UID then
    some (.prim (.entityUID { ty := decName (a.readUidType r), eid := a.readUidEid r }))
  else if tag == TAG_IP then some (ipOfFields (a.ipIsV6 r) (a.ipPre r) (a.ipHi r) (a.ipLo r))
  else none

end Cedarz
