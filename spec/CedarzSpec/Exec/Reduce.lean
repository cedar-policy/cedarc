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
  CedarzSpec.Exec.Reduce — the reducer (docs/symbolic-vm-design.md §6): the
  builders `mkNot`, `mkAnd`, `mkOr`, `mkIte`, `mkAnds` and the rules they
  apply, the literal of a fact and the guard (`factTerm`, `guardOf`), and the
  rewriting of a term under the facts of a state (`norm`). The VM builds every
  connective through these functions; nothing else in `Exec` simplifies
  terms, except the operator cases of `VM.lean` (`symEq`, `symNot`), which
  call `eqBoolLit?` and `negOf?` from here.

  Each rule keeps the value of the term on every input (`Thm/Reduce.lean`).
-/
module

public import CedarzSpec.Exec.Term

namespace Cedarz

open Cedar.Spec Cedar.Data
open Cedarx Cedarx.Packed

/-! ### Building terms (§6)

Constant folding of the pure operators, `true`/`false` as units and absorbers,
and `ite` on a literal condition. Rewriting under the facts of a state is
`norm`, at the end of this file.

The connectives also simplify on terms whose value is a boolean on every
input (`Term.isBool`): an `app` of an operator that returns a boolean
(an `app` that raises evaluates to `false`), a `fails`, and the connectives
themselves. On those, `t` and `t == false` are complements (`compl`), two
error conditions of the same operation exclude each other (`excl`), and the
disjunction of two guards resolves on a complementary pair (`mkOr`). -/

/-- The operators whose value is a boolean when they return. -/
public def Op.boolRes : Op → Bool
  | .notbol | .isempt | .istype _ | .strlik _ | .eqcell | .lssint | .leqint
  | .inuids | .setcon | .setall | .setany | .hastag | .hasatr _ | .exists_
  | .ext .decimalLt | .ext .decimalLe | .ext .decimalGt | .ext .decimalGe
  | .ext .isIpv4 | .ext .isIpv6 | .ext .isLoopback | .ext .isMulticast
  | .ext (.isInRange _) => true
  | _ => false

/-- Terms whose value is a boolean on every input. -/
public def Term.isBool : Term → Bool
  | .lit (.prim (.bool _)) => true
  | .app o _ => o.boolRes
  | .fails .. | .not _ | .and .. | .or .. => true
  | _ => false

/-- `u` if `t` is its negation: `!u`, or `u == false` and the `!` operator on
    a boolean `u`. -/
public def Term.negOf? : Term → Option Term
  | .not u => some u
  | .app .eqcell [u, .lit (.prim (.bool false))] => if u.isBool then some u else none
  | .app .notbol [u] => if u.isBool then some u else none
  | _ => none

/-- Exactly one of `t` and `u` holds, on every input. -/
public def compl (t u : Term) : Bool :=
  t.negOf? == some u || u.negOf? == some t

/-- `t == b`, for a boolean `t`: `t` itself, or the term that `t` negates. -/
public def eqBool? (t : Term) : Bool → Option Term
  | true => if t.isBool then some t else none
  | false =>
    match t.negOf? with
    | some u => if u.isBool then some u else none
    | none => none

/-- `a == b`, where one side is a boolean literal: `eqBool?` of the other. -/
public def eqBoolLit? (a b : Term) : Option Term :=
  match b.asBool? with
  | some c => eqBool? a c
  | none =>
    match a.asBool? with
    | some c => eqBool? b c
    | none => none

/-- `t` and `u` do not both hold, on any input: complements, or two different
    errors of the same operation. -/
public def excl (t u : Term) : Bool :=
  compl t u ||
  match t, u with
  | .fails o ts e, .fails p us f => o == p && ts == us && e != f
  | _, _ => false

/-- `u` holds wherever `t` does. -/
public def implies (t u : Term) : Bool :=
  t == u ||
  match u.negOf? with
  | some v => excl t v
  | none => false

/-- How far `mkOr` looks into the `and`s and `or`s of its operands. -/
public def spine : Nat := 16

/-- The conjuncts of `t` down the right spine of its `and`s, while both sides
    are booleans; at most `n` levels. -/
public def conjs : Nat → Term → List Term
  | n + 1, .and x y => if x.isBool && y.isBool then x :: conjs n y else [.and x y]
  | _, t => [t]

/-- The disjuncts of `t` down the left spine of its `or`s (`mkOr` accumulates
    on the left), while both sides are booleans; at most `n` levels. -/
public def disjs : Nat → Term → List Term
  | n + 1, .or x y => if x.isBool && y.isBool then y :: disjs n x else [.or x y]
  | _, t => [t]

/-- Two conjunctions that are equal but at one position, where they are
    complements: the conjuncts without that position. -/
public def resolve : List Term → List Term → Option (List Term)
  | x :: xs, y :: ys =>
    if x == y then (resolve xs ys).map (x :: ·)
    else if compl x y && xs == ys then some xs
    else none
  | _, _ => none

/-- `xs` without its `i`th conjunct, when it is the complement of the `j`th
    of `ys` and every other conjunct of `ys` is one of the others of `xs`. -/
public def strengthenAt (xs ys : List Term) (i j : Nat) : Option (List Term) :=
  if compl xs[i]! ys[j]! && (ys.eraseIdx j).all ((xs.eraseIdx i).contains ·) then
    some (xs.eraseIdx i)
  else none

/-- `xs` without a conjunct that is the complement of a conjunct of `ys`, when
    every other conjunct of `ys` is one of the others of `xs`: then
    `xs || ys` is `(xs without it) || ys` (self-subsuming resolution). -/
public def strengthen (xs ys : List Term) : Option (List Term) :=
  (List.range xs.length).findSome? fun i => (List.range ys.length).findSome? (strengthenAt xs ys i)

public def mkNot : Term → Term
  | .lit (.prim (.bool b)) => Term.bool (!b)
  | t =>
    match t.negOf? with
    | some u => if u.isBool then u else .not t
    | none => .not t

public def mkAnd (a b : Term) : Term :=
  match a.asBool?, b.asBool? with
  | some false, _ => Term.bool false
  | _, some false => Term.bool false
  | some true, _ => b
  | _, some true => a
  | _, _ =>
    if excl a b then Term.bool false
    else if implies a b then a
    else
      match b with
      | .and b₁ b₂ =>
        if excl a b₁ then Term.bool false
        else if implies a b₁ then .and a b₂
        else .and a b
      | _ => .and a b

/-- `mkAnd` over a list, `true` for none. -/
public def mkAnds : List Term → Term
  | [] => Term.bool true
  | [t] => t
  | t :: ts => mkAnd t (mkAnds ts)

/-- The last step of `mkOr`: `a || b`, where `b` is the complement of a
    disjunct `ds` of `a`, a unit or an absorber. -/
public def mkOrLast (ds : List Term) (a b : Term) : Term :=
  match b.asBool? with
  | some true => Term.bool true
  | some false => a
  | none => if ds.any (compl · b) then Term.bool true else .or a b

/-- `mkOr` without factoring. -/
public def mkOr1 (a b : Term) : Term :=
  match a.asBool?, b.asBool? with
  | some true, _ => Term.bool true
  | _, some true => Term.bool true
  | some false, _ => b
  | _, some false => a
  | _, _ =>
    let ds := disjs spine a
    if ds.any (compl · b) then Term.bool true
    else if implies b a then a
    else if implies a b then b
    else
      let cb := conjs spine b
      match resolve (conjs spine a) cb with
      | some cs => mkAnds cs
      | none =>
        -- `x || (!x && y)` is `x || y`
        let cb' := cb.filter fun c => !ds.any (compl · c)
        if cb'.length < cb.length then mkOrLast ds a (mkAnds cb')
        else
          -- `(x && y) || !y` is `!y || x`
          let db := disjs spine b
          let ca := conjs spine a
          let ca' := ca.filter fun c => !db.any (compl · c)
          if ca'.length < ca.length then mkOrLast db b (mkAnds ca')
          else
            match strengthen ca cb with
            | some cs => mkOrLast db b (mkAnds cs)
            | none =>
              match strengthen cb ca with
              | some cs => mkOrLast ds a (mkAnds cs)
              | none => .or a b

/-- The elements of `xs` whose membership in `ys` is `keep`. -/
public def filterIn (xs ys : List Term) (keep : Bool) : List Term :=
  xs.filter fun x => ys.contains x == keep

/-- `a || b`. When the two conjunctions share conjuncts `cs`, `(cs && ra) ||
    (cs && rb)` is `cs && (ra || rb)`, and `cs` alone when `ra` or `rb` is
    empty (absorption). -/
public def mkOr (a b : Term) : Term :=
  match a.asBool?, b.asBool? with
  | none, none =>
    let ca := conjs spine a
    let cb := conjs spine b
    let cs := filterIn ca cb true
    if cs.length = 0 then mkOr1 a b
    else
      let ra := filterIn ca cb false
      let rb := filterIn cb ca false
      if ra.length = 0 || rb.length = 0 then mkAnds cs
      else mkAnd (mkOr1 (mkAnds ra) (mkAnds rb)) (mkAnds cs)
  | _, _ => mkOr1 a b

/-- `t` where `c` is `b`: an `ite` on `c` is its branch. -/
public def iteBranch (c : Term) (b : Bool) : Term → Term
  | .ite c' t' e' => if c' == c then (if b then t' else e') else .ite c' t' e'
  | t => t

public def mkIte (c t e : Term) : Term :=
  match c.asBool? with
  | some true => t
  | some false => e
  | none =>
    let t := iteBranch c true t
    let e := iteBranch c false e
    if t == e then t
    else
      match t.asBool?, e.asBool? with
      | some true, some false => if c.isBool then c else .ite c t e
      | some false, some true => mkNot c
      | _, _ => .ite c t e

/-! ### Guards -/

/-- The literal of a fact: `t` is `true`, or `t == false`. Not `¬t`, which also
    holds where `t` is not a boolean. `t == false` is the term `t` negates
    when `t` is a negation of a boolean (`eqBool?`). -/
@[inline] public def factTerm : Term × Bool → Term
  | (t, true) => t
  | (t, false) =>
    match eqBool? t false with
    | some u => u
    | none => .app .eqcell [t, Term.bool false]

/-- The conjunction of the literals of `fs` and `rest`, nested to the right, so
    that `conjs` sees each of them. -/
public def guardOf (fs : List (Term × Bool)) (rest : Term) : Term :=
  mkAnds (fs.map factTerm ++ [rest])

/-! ### Rewriting under the facts (§6, stage 1)

A term equal to the term of a fact is that fact's boolean; a term `x` with a
fact `x == A` (or `A == x`) true, `A` a literal, is `A`. -/

public def eqLit? (x : Term) : Term × Bool → Option Term
  | (.app .eqcell [y, .lit a], true) => if y == x then some (.lit a) else none
  | (.app .eqcell [.lit a, y], true) => if y == x then some (.lit a) else none
  | _ => none

public def norm (facts : List (Term × Bool)) (t : Term) : Term :=
  if t.isLit then t
  else match facts.find? (·.1 == t) with
    | some (_, b) => Term.bool b
    | none =>
      match t with
      | .not c =>
        match facts.find? (·.1 == c) with
        | some (_, b) => Term.bool (!b)
        | none => t
      | _ =>
        match facts.findSome? (eqLit? t) with
        | some a => a
        | none => t

end Cedarz
