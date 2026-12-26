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
  CedarzSpec.Exec.VM — the symbolic VM (docs/symbolic-vm-design.md §4–§8).

  It runs the packed programs of a `cedarc` compiled policy set (`PInstr`) on a partial
  input. A state is the state of `ProgSem` (`pc`, stack, result slots,
  handler, last error) on terms, plus a guard: the literals `facts` added at
  each fork, and `rest`, the disjunction left by merges. The machine is a
  worklist of states ordered by pc; all jumps go forward, so when the smallest
  pc is taken every state that reaches it is there, and states at that pc with
  equal stacks and handlers are merged (§7).

  A run ends with leaves: a guard and an outcome on terms. The intended
  invariant (§10): on every concrete input consistent with the partial one and
  well-typed, exactly one leaf's guard is true, and its outcome evaluates to
  the outcome of the concrete run. `Cli/CedarzSpec.lean` tests it.

  Nothing here is proved.
-/
module

public import CedarzSpec.Exec.Input
public import CedarzSpec.Exec.Reduce

namespace Cedarz

open Cedar.Spec Cedar.Data
open Cedarx Cedarx.Packed

/-- A state of the symbolic VM. The head of `stack` is the top. The guard is
    the conjunction of `facts` (`(t, b)`: `t` evaluates to `b`) and `rest`. -/
public structure SState where
  pc : Nat
  facts : List (Term × Bool)
  rest : Term
  stack : List Term
  res : Array Term
  hnd : Option (Nat × Nat)
  err : Term
deriving Inhabited

/-- The outcome of a leaf, on terms: the result slots at `haltpg` (statuses as
    `int` literals or terms), an uncaught error, or the value at `retval`. -/
public inductive SOut where
  | done (res : Array Term)
  | err (e : Error)
  | ok (v : Term)
deriving Inhabited

public structure Leaf where
  guard : Term
  out : SOut
deriving Inhabited

/-- What one step of a state gives. `drop` is a state that faults, which a
    well-typed input never reaches. -/
public inductive Succ where
  | next (s : SState)
  | leaf (l : Leaf)
  | drop

/-- The read-only context of a run. -/
public structure Ctx where
  prog : PProgram
  arena : Arena
  store : PStore
  req : PRequest

/-- The guard of a state, as one term. -/
public def SState.guard (s : SState) : Term :=
  guardOf s.facts s.rest

/-! ### Operators on terms -/

/-- The result of an operator on terms: a value that cannot raise, a value
    unless one of the conditions holds (each with its error, tried in order),
    an error, or a fault. -/
public inductive OpRes where
  | val (t : Term)
  | split (t : Term) (errs : List (Term × Error))
  | err (e : Error)
  | fault

/-- Fold an operator on literals. -/
public def fold (o : Op) (vs : List Value) : OpRes :=
  match evalOp Map.empty o vs with
  | .ok v => .val (.lit v)
  | .error .typeError => .fault
  | .error e => .err e

/-- The generic result: the term, and one condition per error of the
    operator. -/
public def generic (o : Op) (ts : List Term) : OpRes :=
  match o.errors with
  | [] => .val (.app o ts)
  | es => .split (.app o ts) (es.map fun e => (.fails o ts e, e))

public def entityOf? : Term → Option EntityUID
  | .lit (.prim (.entityUID u)) => some u
  | _ => none

public def strOf? : Term → Option String
  | .lit (.prim (.string s)) => some s
  | _ => none

/-- The fields a term is known to have, and whether it may have others: a
    record literal, a `rec` or an `orec`. -/
public def fieldsOf? : Term → Option (List (String × Term) × Bool)
  | .lit (.record m) => some (m.toList.map (fun (k, v) => (k, .lit v)), false)
  | .record fs => some (fs, false)
  | .orec _ fs => some (fs, true)
  | _ => none

/-! The reads of a UID of known type and unknown eid (`uidh`), from the
schema the store carries (`attrBy`, `tagBy`, `ancBy`). -/

/-- `t has a`: `exists t` for a required attribute, `false` for one the type
    does not declare. -/
public def uidhHas? (st : PStore) (t : Term) (a : Attr) : Option Term :=
  match t with
  | .uidh _ ty =>
    (st.schema.bind (attrBy · ty a)).map fun b => if b then .app .exists_ [t] else Term.bool false
  | _ => none

/-- `t.hasTag k`: `false` for a type without tags. -/
public def uidhTag? (st : PStore) (t : Term) : Option Term :=
  match t with
  | .uidh _ ty => if st.schema.bind (tagBy · ty) == some false then some (Term.bool false) else none
  | _ => none

/-- `t in v`, when `v`'s type is not an allowed ancestor type: `t == v` if it
    is `t`'s type, else `false`. -/
public def uidhIn? (st : PStore) (t : Term) (v : EntityUID) : Option Term :=
  match t with
  | .uidh _ ty =>
    if st.schema.bind (ancBy · ty v.ty) == some false then
      some (if ty == v.ty then .app .eqcell [t, .lit (.prim (.entityUID v))] else Term.bool false)
    else none
  | _ => none

/-- `t.a`: it raises `entityDoesNotExist` where `t` does not exist, and for an
    attribute the type does not declare, `attrDoesNotExist` where it does. -/
public def uidhGet? (st : PStore) (t : Term) (a : Attr) : Option (Term × List (Term × Error)) :=
  match t with
  | .uidh _ ty =>
    (st.schema.bind (attrBy · ty a)).map fun b =>
      let nex := (mkNot (.app .exists_ [t]), Error.entityDoesNotExist)
      (.app (.getatr a) [t], if b then [nex] else [nex, (Term.bool true, .attrDoesNotExist)])
  | _ => none

/-- `t has a`, without error: for `hasatc`, and `hasatr`. -/
public def hasT (st : PStore) (t : Term) (a : String) : Term :=
  match entityOf? t with
  | some u => st.hasAttrT u a
  | none =>
    match fieldsOf? t with
    | some (fs, isOpen) =>
      if fs.any (·.1 == a) then Term.bool true
      else if isOpen then .app (.hasatr a) [t] else Term.bool false
    | none =>
      match uidhHas? st t a with
      | some h => h
      | none => .app (.hasatr a) [t]

/-- `t.a`, read where `t has a`. -/
public def attrT (st : PStore) (t : Term) (a : String) : Term :=
  match entityOf? t with
  | some u => st.attrT u a
  | none =>
    match fieldsOf? t >>= fun (fs, _) => (fs.find? (·.1 == a)).map (·.2) with
    | some v => v
    | none => .app (.getatr a) [t]

/-- How deep the reads look into an `ite` of records. -/
public def iteDepth : Nat := 8

/-- `t` is a tree of `ite`s, at most `n` deep, whose leaves have known fields
    (`fieldsOf?`): a record whose fields depend on the conditions. -/
public def recTree : Nat → Term → Bool
  | n + 1, .ite _ x y => recTree n x && recTree n y
  | _, t => (fieldsOf? t).isSome

/-- `t has a` on a tree of records (`recTree`): the `ite` of the leaves'
    answers. -/
public def hasTree (st : PStore) (a : String) : Nat → Term → Term
  | n + 1, .ite c x y => mkIte c (hasTree st a n x) (hasTree st a n y)
  | _, t => hasT st t a

/-- `t.a` on a tree of records, read where `t has a`. -/
public def attrTree (st : PStore) (a : String) : Nat → Term → Term
  | n + 1, .ite c x y => mkIte c (attrTree st a n x) (attrTree st a n y)
  | _, t => attrT st t a

/-- `e has a.b.c` (Cedar's `hasAttrs`): `false` at the first missing
    attribute. -/
public def hasChainT (st : PStore) (t : Term) : List String → Term
  | [] => Term.bool true
  | a :: more => mkAnd (hasTree st a iteDepth t) (hasChainT st (attrTree st a iteDepth t) more)

/-- What the store says of `u in` the set of UIDs `vs`: `some true` if `u in v`
    is `true` for some element `v`, `some false` if it is `false` for all, and
    `none` otherwise; the outer `none` if an element is not a UID. The answer
    does not depend on the order of `vs`, so an implementation may walk a set
    in any order. -/
public def inSetK (st : PStore) (u : EntityUID) : List Value → Option (Option Bool)
  | [] => some (some false)
  | .prim (.entityUID v) :: vs =>
    (inSetK st u vs).map fun k =>
      match (st.inT u v).asBool?, k with
      | some true, _ => some true
      | _, some true => some true
      | some false, k => k
      | none, _ => none
  | _ => none

/-- A pure operator: folded on literals, a term otherwise. -/
public def pureOp (o : Op) (ts : List Term) : OpRes :=
  match Term.lits? ts with
  | some vs => fold o vs
  | none => generic o ts

/-! The reads. On a concrete entity they read the partial store; on a record
term, its known fields. -/

public def symExists (st : PStore) : List Term → OpRes
  | [t] =>
    match entityOf? t with
    | some u => .val (st.existsT u)
    | none => generic .exists_ [t]
  | ts => generic .exists_ ts

public def symHasAttr (st : PStore) (a : String) : List Term → OpRes
  | [t] =>
    match entityOf? t with
    | some u => .val (st.hasAttrT u a)
    | none =>
      match t with
      | .lit v => fold (.hasatr a) [v]
      | _ =>
        match fieldsOf? t with
        | some _ => .val (hasT st t a)
        | none =>
          if recTree iteDepth t then .val (hasTree st a iteDepth t)
          else
            match uidhHas? st t a with
            | some h => .val h
            | none => generic (.hasatr a) [t]
  | ts => generic (.hasatr a) ts

public def symGetAttr (st : PStore) (a : String) : List Term → OpRes
  | [t] =>
    match entityOf? t with
    | some u =>
      .split (st.attrT u a)
        [(mkNot (st.existsT u), .entityDoesNotExist), (mkNot (st.hasAttrT u a), .attrDoesNotExist)]
    | none =>
      match t with
      | .lit v => fold (.getatr a) [v]
      | _ =>
        match fieldsOf? t with
        | some (fs, isOpen) =>
          match fs.find? (·.1 == a) with
          | some (_, v) => .val v
          | none =>
            if isOpen then
              .split (.app (.getatr a) [t]) [(.fails (.getatr a) [t] .attrDoesNotExist, .attrDoesNotExist)]
            else .err .attrDoesNotExist
        | none =>
          if recTree iteDepth t then
            let h := hasTree st a iteDepth t
            match h.asBool? with
            | some true => .val (attrTree st a iteDepth t)
            | some false => .err .attrDoesNotExist
            | none => .split (attrTree st a iteDepth t) [(mkNot h, .attrDoesNotExist)]
          else
            match uidhGet? st t a with
            | some (v, errs) => .split v errs
            | none => generic (.getatr a) [t]
  | ts => generic (.getatr a) ts

public def symHasTag (st : PStore) : List Term → OpRes
  | [t, k] =>
    match entityOf? t, strOf? k with
    | some u, some s => .val (st.hasTagT u s)
    | _, _ =>
      match uidhTag? st t with
      | some h => .val h
      | none => generic .hastag [t, k]
  | ts => generic .hastag ts

public def symGetTag (st : PStore) : List Term → OpRes
  | [t, k] =>
    match entityOf? t, strOf? k with
    | some u, some s =>
      .split (st.tagT u s)
        [(mkNot (st.existsT u), .entityDoesNotExist), (mkNot (st.hasTagT u s), .tagDoesNotExist)]
    | _, _ => generic .gettag [t, k]
  | ts => generic .gettag ts

public def symIn (st : PStore) : List Term → OpRes
  | [t, w] =>
    match entityOf? t, w with
    | some u, .lit (.prim (.entityUID v)) => .val (st.inT u v)
    | some u, .lit (.set vs) =>
      match inSetK st u vs.toList with
      | some (some b) => .val (Term.bool b)
      | some none => generic .inuids [t, w]
      | none => .fault
    | _, .lit (.prim (.entityUID v)) =>
      match uidhIn? st t v with
      | some r => .val r
      | none => generic .inuids [t, w]
    | _, _ => generic .inuids [t, w]
  | ts => generic .inuids ts

/-- `istype` on a UID of known type. -/
public def symIsType (s : String) : List Term → OpRes
  | [.uidh _ ty] => .val (Term.bool (encName ty == s))
  | ts => pureOp (.istype s) ts

/-- `==`: equal terms, a boolean and a boolean literal, and UIDs of different
    known types. -/
public def symEq : List Term → OpRes
  | [a, b] =>
    if a == b then .val (Term.bool true)
    else match eqBoolLit? a b with
    | some u => .val u
    | none =>
    match a, b with
      | .uidh _ ty, .lit (.prim (.entityUID u)) | .lit (.prim (.entityUID u)), .uidh _ ty =>
        if ty != u.ty then .val (Term.bool false) else generic .eqcell [a, b]
      | .uidh _ ty₁, .uidh _ ty₂ =>
        if ty₁ != ty₂ then .val (Term.bool false) else generic .eqcell [a, b]
      | _, _ => pureOp .eqcell [a, b]
  | ts => pureOp .eqcell ts

/-- `!`: the operand of a negation, when it is a boolean. -/
public def symNot : List Term → OpRes
  | [t] =>
    match t.negOf? with
    | some u => if u.isBool then .val u else pureOp .notbol [t]
    | none => pureOp .notbol [t]
  | ts => pureOp .notbol ts

/-- An operator on terms (operands in evaluation order, already normalized). -/
public def symOp (st : PStore) (o : Op) (ts : List Term) : OpRes :=
  match o with
  | .exists_ => symExists st ts
  | .hasatr a => symHasAttr st a ts
  | .getatr a => symGetAttr st a ts
  | .hastag => symHasTag st ts
  | .gettag => symGetTag st ts
  | .inuids => symIn st ts
  | .istype s => symIsType s ts
  | .eqcell => symEq ts
  | .notbol => symNot ts
  | o => pureOp o ts

/-! ### Steps -/

@[inline] public def status (e : Error) : Term := Term.int (errStatus e).toNat

/-- The Cedar error `e` raised at `s` (`ProgSem.raise`). -/
public def raise (s : SState) (e : Error) : Succ :=
  match s.hnd with
  | some (t, h) =>
    if h ≤ s.stack.length then
      .next { s with pc := t, stack := s.stack.drop (s.stack.length - h), hnd := none,
                     err := status e }
    else .drop
  | none => .leaf { guard := s.guard, out := .err e }

/-- Fork `s` on the boolean `c`: `k s' b` for each value `b` that `c` may have,
    with the fact `(c, b)` added. -/
public def branch (s : SState) (c : Term) (k : SState → Bool → List Succ) : List Succ :=
  match (norm s.facts c) with
  | .lit (.prim (.bool b)) => k s b
  | .lit _ => [.drop]
  | c =>
    k { s with facts := (c, true) :: s.facts } true ++
      k { s with facts := (c, false) :: s.facts } false

/-- Push `t` and fall through. -/
@[inline] public def push (s : SState) (rest : List Term) (t : Term) : Succ :=
  .next { s with pc := s.pc + 1, stack := norm s.facts t :: rest }

/-- The error branches of `finishOp`: on each condition `c`, raise its error
    where `c` holds and go on where it does not; push `t` past the last one. -/
public def finishGo (rest : List Term) (t : Term) (s : SState) : List (Term × Error) → List Succ
  | [] => [push s rest t]
  | (c, e) :: more => branch s c fun s b => if b then [raise s e] else finishGo rest t s more

/-- Finish an operator: raise on each error condition that may hold, in order,
    and push the value where none does. -/
public def finishOp (s : SState) (rest : List Term) : OpRes → List Succ
  | .val t => [push s rest t]
  | .err e => [raise s e]
  | .fault => [.drop]
  | .split t errs => finishGo rest t s errs

/-- Pop `n` cells, in evaluation order. -/
public def popN (n : Nat) (stack : List Term) : Option (List Term × List Term) :=
  if n ≤ stack.length then some ((stack.take n).reverse, stack.drop n) else none

/-- An operator on the top `n` cells. -/
public def opN (ctx : Ctx) (s : SState) (o : Op) (n : Nat) : List Succ :=
  match popN n s.stack with
  | some (ts, rest) => finishOp s rest (symOp ctx.store o (ts.map (norm s.facts)))
  | none => [.drop]

/-- `res[k] := v`, or a fault out of range. -/
public def setSlot (s : SState) (k : Nat) (v : Term) (rest : List Term) : Succ :=
  if k < s.res.size then .next { s with pc := s.pc + 1, stack := rest, res := s.res.set! k v }
  else .drop

/-- Pop a boolean and jump to `t` when it is `when`. -/
public def jumpIf (s : SState) (when : Bool) (t : Nat) : List Succ :=
  match s.stack with
  | c :: rest =>
    branch { s with stack := rest } c fun s b =>
      [.next { s with pc := if b == when then t else s.pc + 1 }]
  | [] => [.drop]

/-- `a == b` as a term: `symEq`'s value where it gives one, else the
    operator. `==` never raises. -/
public def eqT (a b : Term) : Term :=
  match symEq [a, b] with
  | .val t => t
  | _ => .app .eqcell [a, b]

/-- `jmpact` on the term `a` of the request variable (the action, the principal or the resource): compare it with each UID literal of the
    table in order, and jump to the target of the first equal one, else to
    `d`. A concrete action takes one path; a symbolic one forks per entry. -/
public def actJump (arena : Arena) (a : Term) : SState → List (Ref × Nat) → Nat → List Succ
  | s, [], d => [.next { s with pc := d }]
  | s, (r, t) :: tbl, d =>
    match litOfRef arena TAG_UID r with
    | some u => branch s (eqT a (.lit u)) fun s b =>
        if b then [.next { s with pc := t }] else actJump arena a s tbl d
    | none => [.drop]

/-- One instruction. -/
public def stepI (ctx : Ctx) (s : SState) : PInstr → List Succ
  | .pshbol b => [push s s.stack (Term.bool b)]
  | .pshint i => [push s s.stack (.lit (.prim (.int i)))]
  | .pshnum t i =>
    match numLit t i with
    | some v => [push s s.stack (.lit v)]
    | none => [.drop]
  | .pshref tag r =>
    match litOfRef ctx.arena tag r with
    | some v => [push s s.stack (.lit v)]
    | none => [.drop]
  | .ldvar_ v => [push s s.stack (ctx.req.var v)]
  | .jmpalw t => [.next { s with pc := t }]
  | .jmpact v tbl d => actJump ctx.arena (norm s.facts (ctx.req.var v)) s tbl d
  | .jmpfal t => jumpIf s false t
  | .jmptru t => jumpIf s true t
  | .retval =>
    match s.stack with
    | v :: _ => [.leaf { guard := s.guard, out := .ok v }]
    | [] => [.drop]
  | .notbol => opN ctx s .notbol 1
  | .negint => opN ctx s .negint 1
  | .isempt => opN ctx s .isempt 1
  | .istype ety => opN ctx s (.istype ety) 1
  | .strlik p => opN ctx s (.strlik p) 1
  | .eqcell => opN ctx s .eqcell 2
  | .lssint => opN ctx s .lssint 2
  | .leqint => opN ctx s .leqint 2
  | .addint => opN ctx s .addint 2
  | .subint => opN ctx s .subint 2
  | .mulint => opN ctx s .mulint 2
  | .inuids => opN ctx s .inuids 2
  | .setcon => opN ctx s .setcon 2
  | .setall => opN ctx s .setall 2
  | .setany => opN ctx s .setany 2
  | .hastag => opN ctx s .hastag 2
  | .gettag => opN ctx s .gettag 2
  | .getatr a _ => opN ctx s (.getatr a) 1
  | .hasatr a => opN ctx s (.hasatr a) 1
  | .hasatc a as =>
    match s.stack with
    | t :: rest => [push s rest (hasChainT ctx.store (norm s.facts t) (a :: as))]
    | [] => [.drop]
  | .mkset_ n =>
    match popN n s.stack with
    | some (ts, rest) =>
      match Term.lits? ts with
      | some vs => [push s rest (.lit (.set (Set.make vs)))]
      | none => [push s rest (.set ts)]
    | none => [.drop]
  | .mkrec_ keys =>
    match popN keys.length s.stack with
    | some (ts, rest) =>
      let kept := (keys.zip ts).filterMap fun (k, t) => k.map (·, t)
      match Term.lits? (kept.map (·.2)) with
      | some vs => [push s rest (.lit (.record (Map.make ((kept.map (·.1)).zip vs))))]
      | none => [push s rest (.record kept)]
    | none => [.drop]
  | .dtoffs => opN ctx s (.ext .offset) 2
  | .dtsinc => opN ctx s (.ext .durationSince) 2
  | .declss => opN ctx s (.ext .decimalLt) 2
  | .decleq => opN ctx s (.ext .decimalLe) 2
  | .decgtr => opN ctx s (.ext .decimalGt) 2
  | .decgeq => opN ctx s (.ext .decimalGe) 2
  | .dumsec => opN ctx s (.ext .toMilliseconds) 1
  | .dusecs => opN ctx s (.ext .toSeconds) 1
  | .dumins => opN ctx s (.ext .toMinutes) 1
  | .duhour => opN ctx s (.ext .toHours) 1
  | .dudays => opN ctx s (.ext .toDays) 1
  | .dttime => opN ctx s (.ext .toTime) 1
  | .dtdate => opN ctx s (.ext .toDate) 1
  | .ipisv4 => opN ctx s (.ext .isIpv4) 1
  | .ipisv6 => opN ctx s (.ext .isIpv6) 1
  | .iploop => opN ctx s (.ext .isLoopback) 1
  | .ipmcst => opN ctx s (.ext .isMulticast) 1
  | .iprnge n => opN ctx s (.ext (.isInRange n)) n
  | .errhlt e => [raise s e]
  | .dupcel k =>
    match s.stack[k]? with
    | some v => [push s s.stack v]
    | none => [.drop]
  | .nipcel =>
    match s.stack with
    | v :: _ :: rest => [.next { s with pc := s.pc + 1, stack := v :: rest }]
    | _ => [.drop]
  | .setres k =>
    match s.stack with
    | c :: rest =>
      let c := norm s.facts c
      let v := match c.asBool? with
        | some b => Term.int (if b then 1 else 0)
        | none => .ite c (Term.int 1) (Term.int 0)
      [setSlot s k v rest]
    | [] => [.drop]
  | .seterr k => [setSlot s k s.err s.stack]
  | .trybeg t =>
    match s.hnd with
    | none => [.next { s with pc := s.pc + 1, hnd := some (t, s.stack.length) }]
    | some _ => [.drop]
  | .tryend => [.next { s with pc := s.pc + 1, hnd := none }]
  | .pickst d =>
    match s.stack.reverse[d]? with
    | some v => [push s s.stack v]
    | none => [.drop]
  | .haltpg => [.leaf { guard := s.guard, out := .done s.res }]

public def step (ctx : Ctx) (s : SState) : List Succ :=
  match ctx.prog[s.pc]? with
  | some i => stepI ctx s i
  | none => [.drop]

/-! ### Merging (§7) -/

/-- States at one pc can merge when their stacks and handlers are equal (and
    their pcs and numbers of slots, which the run never makes differ). -/
@[inline] public def mergeable (s₁ s₂ : SState) : Bool :=
  s₁.pc == s₂.pc && s₁.res.size == s₂.res.size && s₁.hnd == s₂.hnd && s₁.stack == s₂.stack

/-- Merge two states at one pc with equal stacks and handlers: the common facts,
    the disjunction of what is left of each guard, and `ite` on the slots and
    the error register where they differ. -/
public def merge (s₁ s₂ : SState) : SState :=
  let common := s₁.facts.filter (s₂.facts.contains ·)
  let d₁ := guardOf (s₁.facts.filter (!common.contains ·)) s₁.rest
  let d₂ := guardOf (s₂.facts.filter (!common.contains ·)) s₂.rest
  let res := (s₁.res.zip s₂.res).map fun (a, b) => mkIte d₁ a b
  { s₁ with facts := common, rest := mkOr d₁ d₂, res, err := mkIte d₁ s₁.err s₂.err }

/-- Add `s` to the first group it can merge with. -/
public def addToGroups (s : SState) : List SState → List SState
  | [] => [s]
  | g :: gs => if mergeable g s then merge g s :: gs else g :: addToGroups s gs

/-- Merge every group of mergeable states of one pc. -/
public def mergeAll (ss : List SState) : List SState :=
  ss.foldl (fun gs s => addToGroups s gs) []

/-! ### The run -/

/-- Statistics of a run. -/
public structure Stats where
  steps : Nat := 0
  merges : Nat := 0
  drops : Nat := 0
  maxLive : Nat := 0
deriving Repr, Inhabited

/-- The result of a run: its leaves, or `none` when the fuel ran out. -/
public structure SResult where
  leaves : Option (List Leaf)
  stats : Stats
deriving Inhabited

/-- Insert `s` into a worklist ordered by pc. -/
public def insertByPc (s : SState) : List SState → List SState
  | [] => [s]
  | t :: ts => if s.pc < t.pc then s :: t :: ts else t :: insertByPc s ts

/-- Run the worklist: take the states of the smallest pc, merge them, step
    each one. -/
public def loop (ctx : Ctx) (fuel : Nat) (wl : List SState) (leaves : List Leaf) (st : Stats) :
    SResult :=
  match fuel with
  | 0 => { leaves := none, stats := st }
  | fuel + 1 =>
    match wl with
    | [] => { leaves := some leaves.reverse, stats := st }
    | s :: _ =>
      let (here, later) := wl.partition (·.pc == s.pc)
      let merged := mergeAll here
      let st := { st with merges := st.merges + (here.length - merged.length),
                          steps := st.steps + merged.length,
                          maxLive := max st.maxLive wl.length }
      let (wl, leaves, st) := merged.foldl (init := (later, leaves, st)) fun (wl, ls, st) m =>
        (step ctx m).foldl (init := (wl, ls, st)) fun (wl, ls, st) r =>
          match r with
          | .next n => (insertByPc n wl, ls, st)
          | .leaf l => (wl, l :: ls, st)
          | .drop => (wl, ls, { st with drops := st.drops + 1 })
      loop ctx fuel wl leaves st

/-- Run a packed program with `nres` result slots on a partial input. The fuel
    bounds the number of rounds of the worklist (one per pc). -/
public def runSym (prog : PProgram) (arena : Arena) (nres : Nat) (store : PStore)
    (req : PRequest) : SResult :=
  let s0 : SState := { pc := 0, facts := [], rest := Term.bool true, stack := [],
                       res := Array.replicate nres (Term.int 0), hnd := none,
                       err := Term.int 0 }
  loop { prog, arena, store, req } (prog.size * 4 + 16) [s0] [] {}

end Cedarz
