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
  CedarxSpec.Exec.VM — the packed stack machine.

  Stack: parallel arrays — `tags : ByteArray` (one tag byte per cell) and
  `pays : Array UInt64` (one 64-bit payload per cell) — with a `sp` cursor.
  A cell is `(tag, payload)`: `bool` and the numbers (`isNum`: `int`, `decimal`,
  `datetime`, `duration`) carry the value inline (bool as 0/1, a number as the
  Int64 bit pattern); `str`/`uid`/`set`/`rec`/`ip` carry a packed-arena `Ref` in
  the payload. No `List`, no per-step record of boxed values: a push is
  a byte store plus a `UInt64` store.

  The working arena holds literals (seeded) and any composites built at runtime.
  Values read out of the entity store live in the store's own arena; `getAttr`/
  `getTag` copy them into the working arena so every stack `Ref` points into one
  arena. (Copying small attr values is cheap; a two-arena tagging scheme is a
  later optimization.)

  Everything is threaded linearly and kept uniquely owned so the backend mutates
  in place. Fuel bounds the loop.
-/
module

public import CedarxSpec.Exec.Bytecode
public import CedarxSpec.Exec.Arena
public import CedarxSpec.Exec.Limits
public import CedarxSpec.Exec.Store
public import Cedar.Spec.Expr
public import Cedar.Spec.Request
public import Cedar.Spec.Wildcard

namespace Cedarx.Packed

open Cedar.Spec
open Cedar.Data

/-! ### Packed instruction set

Mirror of the inductive ISA, but jump targets and attrs are resolved to the
packed forms the VM consumes. Literals that need the arena (str/uid) are given
as arena `Ref`s baked by the compiler (seeded into the working arena up front);
scalar literals carry their value. -/

public inductive PInstr where
  -- stack / control
  | pshbol (b : Bool)                         -- push bool literal
  | pshint (i : Int64)                        -- push int literal
  | pshnum (tag : UInt8) (i : Int64)          -- push a number of tag `tag` (decimal/datetime/duration)
  | pshref (tag : UInt8) (r : Ref)            -- push pre-seeded str/uid literal ref
  | ldvar_ (v : Var)                          -- push principal/action/resource/context
  | jmpalw (t : Nat)                          -- jump always
  | jmpfal (t : Nat)                          -- pop; jump if false
  | jmptru (t : Nat)                          -- pop; jump if true
  | jmpact (v : Var) (tbl : List (Ref × Nat)) (d : Nat)  -- jump on the UID of request variable `v` (`actTargetP`)
  | retval                                    -- halt with top of stack
  -- unary
  | notbol                                    -- boolean not
  | negint                                    -- checked int negation
  | isempt                                    -- set is empty
  | istype (ety : String)                     -- entity is of type `ety`
  | strlik (p : Pattern)                      -- string `like` pattern
  -- binary scalar
  | eqcell                                    -- structural equality of two cells
  | lssint | leqint                           -- int `<`, `<=`
  | addint | subint | mulint                  -- checked int arithmetic
  -- hierarchy / sets
  | inuids                                    -- `in`: uid in uid, or uid in set of uids
  | setcon | setall | setany                  -- contains, containsAll, containsAny
  -- tags / attributes
  | hastag | gettag                           -- hasTag, getTag
  | getatr (a : String) (g : Nat)             -- get attribute; `g` is a guess of its position, unused here
  | hasatr (a : String)                       -- has attribute
  | hasatc (a : String) (as : List String)    -- has attribute chain (`e has a.b.c`)
  -- construction
  | mkset_ (n : Nat)                          -- pop n cells, push dedup'd set
  | mkrec_ (keys : List (Option String))      -- pop |keys| cells, push record; `none` drops the cell
  -- extensions (integer work on the payload, with the result's tag)
  | dtoffs | dtsinc                           -- datetime offset, durationSince
  | declss | decleq | decgtr | decgeq         -- decimal <, <=, >, >=
  | dumsec                                    -- duration toMilliseconds (retag to int)
  | dusecs | dumins | duhour | dudays         -- duration toSeconds/Minutes/Hours/Days
  | dttime                                    -- datetime toTime
  | dtdate                                    -- datetime toDate (extensionError on overflow)
  | ipisv4 | ipisv6                           -- ip isIpv4, isIpv6
  | iploop | ipmcst                           -- ip isLoopback, isMulticast
  | iprnge (n : Nat)                         -- ip isInRange: target then n-1 ranges
  -- errors
  | errhlt (e : Error)                        -- halt with a statically known error
  -- shared subexpressions
  | dupcel (k : Nat)                          -- push a copy of the cell `k` below the top
  | nipcel                                    -- remove the cell below the top
  -- program structure (`Semantics/ProgSem.lean`)
  | setres (k : Nat)                          -- pop a bool into result slot `k`
  | seterr (k : Nat)                          -- result slot `k` := status of the last caught error
  | trybeg (t : Nat)                          -- install the error handler `t` at the current height
  | tryend                                    -- remove the handler
  | pickst (d : Nat)                          -- push a copy of stack cell `d` (from the bottom)
  | haltpg                                    -- end the program with the result slots
deriving Repr, Inhabited

public abbrev PProgram := Array PInstr

/-! ### VM state -/

/-- Terminal result. `ok` carries the top-of-stack cell at `ret`; `done` the
    result slots at `haltpg`. -/
public inductive POutcome where
  | ok    (tag : UInt8) (pay : UInt64)
  | done  (res : Array UInt8)
  | err   (e : Error)
  | fault                                     -- malformed config (won't happen on well-typed input)
  | outOfFuel                                 -- a fuel bound ran out (loop or helper); not a verdict
  | outOfMemory                               -- the arena reached `UInt32.size` bytes; not a verdict
deriving Repr, Inhabited

/-- The machine. Stack is parallel `tags`/`pays`; `sp` is the count of live
    cells. `arena` is the working value heap. `store` is read-only here.
    `halted` carries the terminal outcome once set, so `step` can return a plain
    `VM` (consumed in a tail call) instead of an `Except`-wrapped value — this
    lets Lean update the record's fields in place (FBIP) rather than allocating
    a fresh `VM` per instruction. -/
public structure VM where
  pc     : Nat
  sp     : Nat
  tags   : ByteArray
  pays   : Array UInt64
  arena  : Arena
  halted : Option POutcome := none

/-- Answer of a fuel-bounded boolean helper: `no`, `yes`, or `outOfFuel` when
    the helper's fuel ran out before it reached an answer. A field-free enum, so
    it is passed unboxed like a `Bool`. The VM turns `outOfFuel` into
    `POutcome.outOfFuel` instead of treating it as either answer. -/
public inductive FBool where
  | no
  | yes
  | outOfFuel
deriving Repr, Inhabited, DecidableEq

@[inline] public def FBool.ofBool (b : Bool) : FBool := if b then .yes else .no

/-! ### Structural value equality over the packed arena (order-insensitive for
     sets/records, dup-free sets assumed from the builder). -/

/-- Find a record field by key. Total: self-recursion on `i`, bounded by `n`
    (no re-entry into the composite-equality mutual block). -/
public def recFind (a : Arena) (r : Ref) (n : Nat) (key : String) (i : Nat) : Option Ref :=
  if _h : i >= n then none
  else
    let (k, v) := a.recField r i
    if a.readStr k == key then some v else recFind a r n key (i + 1)
termination_by n - i
decreasing_by
  simp_wf
  omega

/- Structural value equality over the packed arena. Sets/records are compared
   order-insensitively (sets are dup-free from the builder/mkSet).

   Totality: the recursion descends into nested set/record elements, so the
   decreasing measure is not any index but the *depth/size* of the arena value.
   A single `fuel : Nat`, decremented on every recursive call in the block,
   gives a trivial structural `termination_by fuel`. Callers pass a fuel bound
   derived from the arena size (`arena.size * arena.size`), which always exceeds
   the number of comparisons for a value packed into an arena of that size.
   If the fuel does run out the answer is `FBool.outOfFuel`, never a guessed
   `yes`/`no`. The scalar branches of `refEq` return before recursing, so the
   only cost on the scalar hot path is one `fuel` pattern match. -/
mutual
public def refEq (fuel : Nat) (a : Arena) (t₁ : UInt8) (r₁ : Ref) (t₂ : UInt8) (r₂ : Ref) : FBool :=
  match fuel with
  | 0 => .outOfFuel
  | fuel+1 =>
  if t₁ != t₂ then .no
  else if t₁ == TAG_BOOL then .ofBool (a.readBool r₁ == a.readBool r₂)
  else if isNum t₁ then .ofBool (a.readInt r₁ == a.readInt r₂)
  else if t₁ == TAG_STR then .ofBool (a.readStr r₁ == a.readStr r₂)
  else if t₁ == TAG_UID then
    .ofBool (a.readUidType r₁ == a.readUidType r₂ && a.readUidEid r₁ == a.readUidEid r₂)
  else if t₁ == TAG_SET then
    let n₁ := a.setCount r₁; let n₂ := a.setCount r₂
    if n₁ != n₂ then .no else setSubset fuel a r₁ n₁ r₂ n₂ 0
  else if t₁ == TAG_REC then
    let n₁ := a.recCount r₁; let n₂ := a.recCount r₂
    if n₁ != n₂ then .no else recSubset fuel a r₁ n₁ r₂ n₂ 0
  else if t₁ == TAG_IP then
    .ofBool (a.ipIsV6 r₁ == a.ipIsV6 r₂ && a.ipPre r₁ == a.ipPre r₂ &&
      a.ipHi r₁ == a.ipHi r₂ && a.ipLo r₁ == a.ipLo r₂)
  else .no
termination_by fuel

/-- Every element of set `r₁` (indices `i..n₁`) is found in set `r₂`. -/
public def setSubset (fuel : Nat) (a : Arena) (r₁ : Ref) (n₁ : Nat) (r₂ : Ref) (n₂ i : Nat) : FBool :=
  match fuel with
  | 0 => .outOfFuel
  | fuel+1 =>
  if i >= n₁ then .yes
  else
    let e := a.setElem r₁ i
    match setMem fuel a e (a.tag e) r₂ n₂ 0 with
    | .yes => setSubset fuel a r₁ n₁ r₂ n₂ (i + 1)
    | r => r
termination_by fuel

/-- Is element `(te,re)` in set `r₂` (indices `j..n₂`)? -/
public def setMem (fuel : Nat) (a : Arena) (re : Ref) (te : UInt8) (r₂ : Ref) (n₂ j : Nat) : FBool :=
  match fuel with
  | 0 => .outOfFuel
  | fuel+1 =>
  if j >= n₂ then .no
  else
    let e := a.setElem r₂ j
    match refEq fuel a te re (a.tag e) e with
    | .no => setMem fuel a re te r₂ n₂ (j + 1)
    | r => r
termination_by fuel

/-- Every field of record `r₁` (indices `i..n₁`) has a matching key+value in `r₂`. -/
public def recSubset (fuel : Nat) (a : Arena) (r₁ : Ref) (n₁ : Nat) (r₂ : Ref) (n₂ i : Nat) : FBool :=
  match fuel with
  | 0 => .outOfFuel
  | fuel+1 =>
  if i >= n₁ then .yes
  else
    let (k₁, v₁) := a.recField r₁ i
    let kStr := a.readStr k₁
    match recFind a r₂ n₂ kStr 0 with
    | some v₂ =>
      match refEq fuel a (a.tag v₁) v₁ (a.tag v₂) v₂ with
      | .yes => recSubset fuel a r₁ n₁ r₂ n₂ (i + 1)
      | r => r
    | none => .no
termination_by fuel
end

/- Deep-copy a value from the store's arena into the working arena, returning
    the working arena and the new ref. Small values (scalars) are a couple of
    appends. Totality: a single `fuel`, decremented on every recursive call,
    bounds the copy by the source value's size; callers pass `src.size`, which
    exceeds the number of nodes in any value packed into `src`. `none` means the
    fuel ran out. -/
mutual
public def copyValue (fuel : Nat) (src : Arena) (sr : Ref) (dst : Arena) : Option (Arena × Ref) :=
  match fuel with
  | 0 => none
  | fuel+1 =>
  let t := src.tag sr
  if t == TAG_BOOL then some (dst.pushBool (src.readBool sr))
  else if isNum t then some (dst.pushNum t (src.readInt sr))
  else if t == TAG_STR then some (dst.pushStr (src.readStr sr))
  else if t == TAG_UID then some (dst.pushUid (src.readUidType sr) (src.readUidEid sr))
  else if t == TAG_SET then
    let n := src.setCount sr
    match copySetLoop fuel src sr n 0 dst [] with
    | some (dst, refs) => some (dst.pushSet refs)
    | none => none
  else if t == TAG_REC then
    let n := src.recCount sr
    match copyRecLoop fuel src sr n 0 dst [] with
    | some (dst, fields) => some (dst.pushRec fields)
    | none => none
  else if t == TAG_IP then
    some (dst.pushIp (src.ipIsV6 sr) (src.ipPre sr) (src.ipHi sr) (src.ipLo sr))
  else some (dst, 0)
termination_by fuel

/-- Copy set elements `[i, n)` of `sr` into `dst`, accumulating new refs. -/
public def copySetLoop (fuel : Nat) (src : Arena) (sr : Ref) (n i : Nat) (dst : Arena)
    (acc : List Ref) : Option (Arena × List Ref) :=
  match fuel with
  | 0 => none
  | fuel+1 =>
  if i >= n then some (dst, acc.reverse)
  else
    match copyValue fuel src (src.setElem sr i) dst with
    | some (dst, r) => copySetLoop fuel src sr n (i + 1) dst (r :: acc)
    | none => none
termination_by fuel

/-- Copy record fields `[i, n)` of `sr` into `dst`, accumulating (key,val) refs. -/
public def copyRecLoop (fuel : Nat) (src : Arena) (sr : Ref) (n i : Nat) (dst : Arena)
    (acc : List (Ref × Ref)) : Option (Arena × List (Ref × Ref)) :=
  match fuel with
  | 0 => none
  | fuel+1 =>
  if i >= n then some (dst, acc.reverse)
  else
    let (k, v) := src.recField sr i
    let (dst, kr) := dst.pushStr (src.readStr k)
    match copyValue fuel src v dst with
    | some (dst, vr) => copyRecLoop fuel src sr n (i + 1) dst ((kr, vr) :: acc)
    | none => none
termination_by fuel
end

/-! ### step / run -/

/-- The target of `jmpact tbl d` on the action `u`: the target of the first
    entry whose arena UID (at its ref) is `u`, `d` if there is none. -/
public def actTargetP (a : Arena) (u : EntityUID) : List (Ref × Nat) → Nat → Nat
  | [], d => d
  | (r, t) :: tbl, d =>
    if a.readUidType r == encName u.ty && a.readUidEid r == u.eid then t else actTargetP a u tbl d

/-- Materialize a stack cell into the arena, returning its arena `Ref`. For
    `bool` and the numbers the payload is the inline value, so a cell is written; for
    composites the payload is already a `Ref`. -/
@[inline] public def ensureRef (a : Arena) (tag : UInt8) (pay : UInt64) : Arena × Ref :=
  if tag == TAG_BOOL then a.pushBool (pay != 0)
  else if isNum tag then a.pushNum tag pay.toInt64
  else (a, pay.toUInt32)

/-- Equality of two stack cells. Scalars compare inline (no arena work);
    anything else goes through `refEq` on arena refs. -/
@[inline] public def cellEq (fuel : Nat) (a : Arena) (t₁ : UInt8) (p₁ : UInt64) (t₂ : UInt8) (p₂ : UInt64) : FBool :=
  if t₁ != t₂ then .no
  else if t₁ == TAG_BOOL then .ofBool ((p₁ != 0) == (p₂ != 0))
  else if isNum t₁ then .ofBool (p₁ == p₂)
  else refEq fuel a t₁ p₁.toUInt32 t₂ p₂.toUInt32

/-- Read an arena value at `r` into a stack cell `(tag, payload)`. Scalars are
    read inline (payload is the value); composites keep the ref as payload. The
    inverse of `ensureRef`. -/
@[inline] public def cellFromRef (a : Arena) (r : Ref) : UInt8 × UInt64 :=
  let t := a.tag r
  if t == TAG_BOOL then (TAG_BOOL, if a.readBool r then 1 else 0)
  else if isNum t then (t, (a.readInt r).toUInt64)
  else (t, r.toUInt64)

/-- Any element uid of set `rs` (count `n`) is an ancestor-or-self of `(st,se)`.
    Total: decreasing on `n - j` (does not re-enter `refEq`). -/
public def anyMemUid (a : Arena) (store : Store) (st se : String) (rs : Ref) (n j : Nat) : Bool :=
  if _h : j >= n then false
  else
    let e := a.setElem rs j
    if store.memUid st se (a.readUidType e) (a.readUidEid e) then true
    else anyMemUid a store st se rs n (j + 1)
termination_by n - j
decreasing_by simp_wf; omega

/-- Any element of set `rb` (count `nb`) is in set `ra` (count `na`). Stays
    Total: its own loop decreases on `nb - j`; the inner `setMem` is given
    `fuel`. -/
public def anyInSet (fuel : Nat) (a : Arena) (rb : Ref) (nb : Nat) (ra : Ref) (na j : Nat) : FBool :=
  if _h : j >= nb then .no
  else
    let e := a.setElem rb j
    match setMem fuel a e (a.tag e) ra na 0 with
    | .no => anyInSet fuel a rb nb ra na (j + 1)
    | r => r
termination_by nb - j
decreasing_by simp_wf; omega

/- Recursive helpers used by the execution loop. -/

/- Chained hasAttr over a record/entity base (extHasAttr), possibly descending
   into store values; an entity-valued attribute continues on that entity. Takes the working arena directly. Total: structural
   recursion on the attr list (each case drops the head), and `recFind` is total. -/
mutual
public def hasAttrChainP (arena : Arena) (store : Store) (tb : UInt8) (pb : Ref) : List String → Bool
  | [] => true
  | attr :: more =>
    if tb == TAG_REC then
      match recFind arena pb (arena.recCount pb) attr 0 with
      | some v => hasAttrChainP arena store (arena.tag v) v more
      | none => false
    else if tb == TAG_UID then
      let ty := arena.readUidType pb; let eid := arena.readUidEid pb
      match store.attrRef? ty eid attr with
      | some sr => hasAttrChainStoreP store (store.arena.tag sr) sr more
      | none => false
    else false
public def hasAttrChainStoreP (store : Store) (tb : UInt8) (sr : Ref) : List String → Bool
  | [] => true
  | attr :: more =>
    if tb == TAG_REC then
      match recFind store.arena sr (store.arena.recCount sr) attr 0 with
      | some v => hasAttrChainStoreP store (store.arena.tag v) v more
      | none => false
    else if tb == TAG_UID then
      -- an entity-valued attribute: continue on that entity's attributes
      -- (Cedar's `hasAttrs` uses `attrsOrEmpty`, so a missing entity is `false`)
      let ty := store.arena.readUidType sr; let eid := store.arena.readUidEid sr
      match store.attrRef? ty eid attr with
      | some sr' => hasAttrChainStoreP store (store.arena.tag sr') sr' more
      | none => false
    else false
end

/-- Materialize stack cells `[start, start+cnt)` (read from `tags`/`pays`) into
    arena refs, in stack order. Total: structural on `cnt`. -/
public def collectRefsP (a : Arena) (tags : ByteArray) (pays : Array UInt64)
    (start cnt : Nat) (acc : List Ref) : Arena × List Ref :=
  match cnt with
  | 0 => (a, acc.reverse)
  | cnt + 1 =>
    let (a, r) := ensureRef a (tags.get! start) (pays[start]!)
    collectRefsP a tags pays (start + 1) cnt (r :: acc)

/-- Drop later `refEq` duplicates, keeping first occurrences. Total: structural
    recursion on the input list, carrying the kept refs as an accumulator and
    testing membership against it. Order of first occurrences is preserved.
    `none` means a `refEq` ran out of fuel. -/
public def dedupRefs (fuel : Nat) (a : Arena) (refs : List Ref) : Option (List Ref) :=
  go refs []
where
  seen (a : Arena) (y : Ref) : List Ref → FBool
  | [] => .no
  | x :: xs =>
    match refEq fuel a (a.tag x) x (a.tag y) y with
    | .no => seen a y xs
    | r => r
  go : List Ref → List Ref → Option (List Ref)
  | [], acc => some acc.reverse
  | r :: rs, acc =>
    match seen a r acc with
    | .no => go rs (r :: acc)
    | .yes => go rs acc
    | .outOfFuel => none

/-- Build record fields: key string + materialized value cell (stack order).
    A `none` key drops its cell (a later duplicate key of a record literal; Cedar
    keeps the first binding). Total: structural on `keys`. -/
public def buildRecFieldsP (a : Arena) (tags : ByteArray) (pays : Array UInt64)
    (keys : List (Option String)) (start : Nat) : Arena × List (Ref × Ref) :=
  match keys with
  | [] => (a, [])
  | none :: ks => buildRecFieldsP a tags pays ks (start + 1)
  | some k :: ks =>
    let (a, kr) := a.pushStr k
    let (a, vr) := ensureRef a (tags.get! start) (pays[start]!)
    let (a, rest) := buildRecFieldsP a tags pays ks (start + 1)
    (a, (kr, vr) :: rest)


/-! ### Execution loop (mutable locals, no per-instruction record)

The hot loop carries the machine as separate `let mut` locals in an `Id.run do`
block — `pc`, `sp`, the stack arrays `tags`/`pays`, and the working `arena`. No
`VM` record is built per instruction, so `tags.set!`/`pays.set!` on the
uniquely-held arrays mutate in place and nothing is allocated per step. The
opcode dispatch is inlined here (the old `step` function and its `{ m with … }`
rebuilds are gone). Semantics are identical to the earlier `step`; the 73 Spec
differential tests are the gate. -/

/-! ### Datetime/duration conversions on the erased `Int64` ms value

`Int64` `/` truncates toward zero and `%` takes the sign of the dividend. The
spec's nested `toSeconds`/`toMinutes`/… divisions collapse to one division
because truncating division satisfies `(a / b) / c = a / (b * c)` for positive
`b`, `c`. -/

public def msPerDay : Int64 := 86400000

/-- `toTime`: milliseconds since midnight, in `[0, msPerDay)`. -/
@[inline] public def timeOfDay (v : Int64) : Int64 :=
  let r := v % msPerDay
  if r < 0 then r + msPerDay else r

/-- `toDate`: floor to midnight. `v - v % msPerDay` truncates toward zero; for a
    negative non-midnight `v` one more day is subtracted, which can leave the
    `Int64` range (then `none`, i.e. `extensionError`). -/
@[inline] public def dateFloor? (v : Int64) : Option Int64 :=
  let r := v % msPerDay
  let t := v - r
  if r < 0 then t.sub? msPerDay else some t

/-! ### IP address ranges on the packed `(v6, prefix, hi, lo)` fields

A CIDR `addr/p` over an `n`-bit address (`n` = 32 or 128) covers
`[lo, hi]` where `lo` clears the low `n - p` bits of `addr` and `hi` sets them.
This is the spec's `CIDR.range` (`lo := (addr >>> w) <<< w`,
`hi := lo + (1 <<< w) - 1` with `w = n - p`): `lo` has its low `w` bits clear, so
adding `2^w - 1` is the same as or-ing it in, including the wrap-around case
`w = n`. 128-bit values are `(hi, lo)` pairs of `UInt64` compared
lexicographically. -/

/-- Low-`w`-bits mask of a 128-bit value as a `(hi, lo)` pair, `w ≤ 128`. -/
@[inline] public def ipLowMask (w : UInt64) : UInt64 × UInt64 :=
  if w ≥ 128 then (0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF)
  else if w ≥ 64 then ((1 <<< (w - 64)) - 1, 0xFFFFFFFFFFFFFFFF)
  else (0, (1 <<< w) - 1)

/-- The range `(lo.hi, lo.lo, hi.hi, hi.lo)` covered by an IP value. -/
@[inline] public def ipRangeOf (v6 : Bool) (pre : UInt8) (ah al : UInt64) :
    UInt64 × UInt64 × UInt64 × UInt64 :=
  let n : UInt64 := if v6 then 128 else 32
  let (mh, ml) := ipLowMask (n - pre.toUInt64)
  let lh := ah &&& ~~~mh; let ll := al &&& ~~~ml
  (lh, ll, lh ||| mh, ll ||| ml)

/-- Unsigned 128-bit `≤` on `(hi, lo)` pairs. -/
@[inline] public def u128Le (ah al bh bl : UInt64) : Bool :=
  ah < bh || (ah == bh && al ≤ bl)

/-- Is the range of IP value `r₁` inside that of `r₂` (same version)? This is
    `IPNet.inRange`: `r₂.hi ≥ r₁.hi && r₁.lo ≥ r₂.lo`. -/
@[inline] public def ipInRangeOf (v6₁ : Bool) (p₁ : UInt8) (h₁ l₁ : UInt64)
    (v6₂ : Bool) (p₂ : UInt8) (h₂ l₂ : UInt64) : Bool :=
  v6₁ == v6₂ &&
  let (lh₁, ll₁, hh₁, hl₁) := ipRangeOf v6₁ p₁ h₁ l₁
  let (lh₂, ll₂, hh₂, hl₂) := ipRangeOf v6₂ p₂ h₂ l₂
  u128Le hh₁ hl₁ hh₂ hl₂ && u128Le lh₂ ll₂ lh₁ ll₁

@[inline] public def ipInRange (a : Arena) (r₁ r₂ : Ref) : Bool :=
  ipInRangeOf (a.ipIsV6 r₁) (a.ipPre r₁) (a.ipHi r₁) (a.ipLo r₁)
              (a.ipIsV6 r₂) (a.ipPre r₂) (a.ipHi r₂) (a.ipLo r₂)

/-- `isInRange` with several ranges: is the IP at `t` in the range of any of the
    `k` IP refs in `pays[i]`, `pays[i+1]`, …? -/
public def ipInRangeAny (a : Arena) (t : Ref) (pays : Array UInt64) (i : Nat) : Nat → Bool
  | 0 => false
  | k+1 => ipInRange a t (pays[i]!).toUInt32 || ipInRangeAny a t pays (i+1) k

/-- `isLoopback`: in `127.0.0.0/8` (IPv4) or `::1/128` (IPv6). -/
@[inline] public def ipIsLoopback (a : Arena) (r : Ref) : Bool :=
  let v6 := a.ipIsV6 r
  if v6 then ipInRangeOf true (a.ipPre r) (a.ipHi r) (a.ipLo r) true 128 0 1
  else ipInRangeOf false (a.ipPre r) (a.ipHi r) (a.ipLo r) false 8 0 0x7F000000

/-- `isMulticast`: in `224.0.0.0/4` (IPv4) or `ff00::/8` (IPv6). -/
@[inline] public def ipIsMulticast (a : Arena) (r : Ref) : Bool :=
  let v6 := a.ipIsV6 r
  if v6 then ipInRangeOf true (a.ipPre r) (a.ipHi r) (a.ipLo r) true 8 0xFF00000000000000 0
  else ipInRangeOf false (a.ipPre r) (a.ipHi r) (a.ipLo r) false 4 0 0xE0000000

/-- Fuel bound: forward-only jumps ⇒ linear in program length. -/
public def fuelBound (prog : PProgram) : Nat := prog.size * 4 + 16

/-- Max stack depth bound (each instruction grows the stack by ≤1). -/
public def stackCap (prog : PProgram) : Nat := prog.size + 8


set_option hygiene false in
/-- A Cedar error `e` at the current instruction: with a handler installed
    (`hnd = t + 1`, at height `hsp ≤ sp`), continue at `t` with the stack at
    height `hsp` and the arena of before the instruction, or the seed arena if
    `hsp = 0`; otherwise end the
    run. Used only inside `go`, whose arguments it names. -/
local macro "throw% " e:term:max : term =>
  `(if hnd != 0 && hsp ≤ sp then
      go prog req store seed res 0 0 (errStatus $e) fuel (hnd-1) hsp tags pays
        (if hsp == 0 then seed else arena)
    else (.err $e, arena))

/-- The execution loop as an explicit-argument tail-recursive function: `pc`,
    `sp`, the stack arrays `tags`/`pays`, and the working `arena` are separate
    parameters (not a record, not a `do`/`let mut` state tuple). Each branch
    tail-calls `go` with the updated pieces, so scalars stay unboxed and the
    uniquely-held arrays mutate in place — no per-instruction allocation. -/
public def go
    (prog : PProgram)
    (req : Request)
    (store : Store)
    (seed : Arena)
    (res : Array UInt8)
    (hnd hsp : Nat)
    (err : UInt8)
    (fuel pc sp : Nat)
    (tags : ByteArray)
    (pays : Array UInt64)
    (arena : Arena)
    : POutcome × Arena :=
  match fuel with
  | 0 => (.outOfFuel, arena)
  | fuel+1 =>
  match prog[pc]? with
  | none => (.fault, arena)
  | some instr =>
    match instr with
    | .pshbol b =>
      go prog req store seed res hnd hsp err fuel (pc+1) (sp+1) (tags.set! sp TAG_BOOL) (pays.set! sp (if b then 1 else 0)) arena
    | .pshint i =>
      go prog req store seed res hnd hsp err fuel (pc+1) (sp+1) (tags.set! sp TAG_INT) (pays.set! sp i.toUInt64) arena
    | .pshnum t i =>
      go prog req store seed res hnd hsp err fuel (pc+1) (sp+1) (tags.set! sp t) (pays.set! sp i.toUInt64) arena
    | .pshref t r =>
      go prog req store seed res hnd hsp err fuel (pc+1) (sp+1) (tags.set! sp t) (pays.set! sp r.toUInt64) arena
    | .ldvar_ v =>
      let val : Value := match v with
        | .principal => .prim (.entityUID req.principal)
        | .action    => .prim (.entityUID req.action)
        | .resource  => .prim (.entityUID req.resource)
        | .context   => .record req.context
      match eraseP arena val with
      | some (a, r) =>
        if a.fits then
          go prog req store seed res hnd hsp err fuel (pc+1) (sp+1) (tags.set! sp (a.tag r)) (pays.set! sp r.toUInt64) a
        else (.outOfMemory, a)
      -- Unreachable (`eraseP` never fails). The arena of this branch is not
      -- the old one, so that `eraseP` holds the only reference to it and
      -- appends in place.
      | none => (.fault, default)
    | .jmpalw t => go prog req store seed res hnd hsp err fuel t sp tags pays arena
    | .jmpact v tbl d =>
      match varUid req v with
      | some u => go prog req store seed res hnd hsp err fuel (actTargetP arena u tbl d) sp tags pays arena
      | none => (.fault, arena)
    | .jmpfal t =>
      let vv := pays[sp-1]!
      go prog req store seed res hnd hsp err fuel (if vv == 0 then t else pc+1) (sp-1) tags pays arena
    | .jmptru t =>
      let vv := pays[sp-1]!
      go prog req store seed res hnd hsp err fuel (if vv != 0 then t else pc+1) (sp-1) tags pays arena
    | .notbol =>
      let vv := pays[sp-1]!
      go prog req store seed res hnd hsp err fuel (pc+1) sp tags (pays.set! (sp-1) (if vv == 0 then 1 else 0)) arena
    | .negint =>
      match (pays[sp-1]!).toInt64.neg? with
      | some r => go prog req store seed res hnd hsp err fuel (pc+1) sp tags (pays.set! (sp-1) r.toUInt64) arena
      | none => throw% .arithBoundsError
    | .isempt =>
      let empty := arena.setCount (pays[sp-1]!).toUInt32 == 0
      go prog req store seed res hnd hsp err fuel (pc+1) sp (tags.set! (sp-1) TAG_BOOL) (pays.set! (sp-1) (if empty then 1 else 0)) arena
    | .istype ety =>
      let ok := arena.readUidType (pays[sp-1]!).toUInt32 == ety
      go prog req store seed res hnd hsp err fuel (pc+1) sp (tags.set! (sp-1) TAG_BOOL) (pays.set! (sp-1) (if ok then 1 else 0)) arena
    | .strlik p =>
      let ok := wildcardMatch (arena.readStr (pays[sp-1]!).toUInt32) p
      go prog req store seed res hnd hsp err fuel (pc+1) sp (tags.set! (sp-1) TAG_BOOL) (pays.set! (sp-1) (if ok then 1 else 0)) arena
    | .eqcell =>
      let t2 := tags.get! (sp-1); let p2 := pays[sp-1]!
      let t1 := tags.get! (sp-2); let p1 := pays[sp-2]!
      match cellEq (arena.size * arena.size + 1) arena t1 p1 t2 p2 with
      | .outOfFuel => (.outOfFuel, arena)
      | b => go prog req store seed res hnd hsp err fuel (pc+1) (sp-1) (tags.set! (sp-2) TAG_BOOL) (pays.set! (sp-2) (if b == .yes then 1 else 0)) arena
    | .lssint =>
      let j := (pays[sp-1]!).toInt64; let i := (pays[sp-2]!).toInt64
      go prog req store seed res hnd hsp err fuel (pc+1) (sp-1) (tags.set! (sp-2) TAG_BOOL) (pays.set! (sp-2) (if i < j then 1 else 0)) arena
    | .leqint =>
      let j := (pays[sp-1]!).toInt64; let i := (pays[sp-2]!).toInt64
      go prog req store seed res hnd hsp err fuel (pc+1) (sp-1) (tags.set! (sp-2) TAG_BOOL) (pays.set! (sp-2) (if i ≤ j then 1 else 0)) arena
    | .addint | .subint | .mulint =>
      let j := (pays[sp-1]!).toInt64; let i := (pays[sp-2]!).toInt64
      let rv := match instr with | .addint => i.add? j | .subint => i.sub? j | _ => i.mul? j
      match rv with
      | some r => go prog req store seed res hnd hsp err fuel (pc+1) (sp-1) (tags.set! (sp-2) TAG_INT) (pays.set! (sp-2) r.toUInt64) arena
      | none => throw% .arithBoundsError
    | .inuids =>
      let t2 := tags.get! (sp-1); let p2 := (pays[sp-1]!).toUInt32
      let r1 := (pays[sp-2]!).toUInt32
      let st := arena.readUidType r1; let se := arena.readUidEid r1
      let b := if t2 == TAG_UID then store.memUid st se (arena.readUidType p2) (arena.readUidEid p2)
               else anyMemUid arena store st se p2 (arena.setCount p2) 0
      go prog req store seed res hnd hsp err fuel (pc+1) (sp-1) (tags.set! (sp-2) TAG_BOOL) (pays.set! (sp-2) (if b then 1 else 0)) arena
    | .setcon =>
      let te := tags.get! (sp-1); let peRaw := pays[sp-1]!
      let rs := (pays[sp-2]!).toUInt32
      let (ar, pe) := ensureRef arena te peRaw
      if ar.fits then
        match setMem (ar.size * ar.size + 1) ar pe te rs (ar.setCount rs) 0 with
        | .outOfFuel => (.outOfFuel, ar)
        | b => go prog req store seed res hnd hsp err fuel (pc+1) (sp-1) (tags.set! (sp-2) TAG_BOOL) (pays.set! (sp-2) (if b == .yes then 1 else 0)) ar
      else (.outOfMemory, ar)
    | .setall =>
      let rb := (pays[sp-1]!).toUInt32; let ra := (pays[sp-2]!).toUInt32
      match setSubset (arena.size * arena.size + 1) arena rb (arena.setCount rb) ra (arena.setCount ra) 0 with
      | .outOfFuel => (.outOfFuel, arena)
      | b => go prog req store seed res hnd hsp err fuel (pc+1) (sp-1) (tags.set! (sp-2) TAG_BOOL) (pays.set! (sp-2) (if b == .yes then 1 else 0)) arena
    | .setany =>
      let rb := (pays[sp-1]!).toUInt32; let ra := (pays[sp-2]!).toUInt32
      match anyInSet (arena.size * arena.size + 1) arena rb (arena.setCount rb) ra (arena.setCount ra) 0 with
      | .outOfFuel => (.outOfFuel, arena)
      | b => go prog req store seed res hnd hsp err fuel (pc+1) (sp-1) (tags.set! (sp-2) TAG_BOOL) (pays.set! (sp-2) (if b == .yes then 1 else 0)) arena
    | .hastag =>
      let rt := (pays[sp-1]!).toUInt32; let ru := (pays[sp-2]!).toUInt32
      let b := store.hasTag (arena.readUidType ru) (arena.readUidEid ru) (arena.readStr rt)
      go prog req store seed res hnd hsp err fuel (pc+1) (sp-1) (tags.set! (sp-2) TAG_BOOL) (pays.set! (sp-2) (if b then 1 else 0)) arena
    | .gettag =>
      let rt := (pays[sp-1]!).toUInt32; let ru := (pays[sp-2]!).toUInt32
      let ty := arena.readUidType ru; let eid := arena.readUidEid ru; let tag := arena.readStr rt
      if !(store.exists? ty eid) then throw% .entityDoesNotExist
      else match store.tagRef? ty eid tag with
        | some sr =>
          let st := store.arena.tag sr
          if st == TAG_BOOL then
            go prog req store seed res hnd hsp err fuel (pc+1) (sp-1) (tags.set! (sp-2) TAG_BOOL) (pays.set! (sp-2) (if store.arena.readBool sr then 1 else 0)) arena
          else if isNum st then
            go prog req store seed res hnd hsp err fuel (pc+1) (sp-1) (tags.set! (sp-2) st) (pays.set! (sp-2) (store.arena.readInt sr).toUInt64) arena
          else
            match copyValue (store.arena.size * store.arena.size + 1) store.arena sr arena with
            | some (a, r) =>
              if a.fits then
                go prog req store seed res hnd hsp err fuel (pc+1) (sp-1) (tags.set! (sp-2) st) (pays.set! (sp-2) r.toUInt64) a
              else (.outOfMemory, a)
            | none => (.outOfFuel, default)   -- unreachable; see `ldvar_`
        | none => throw% .tagDoesNotExist
    | .getatr a _ =>
      let tb := tags.get! (sp-1); let pb := (pays[sp-1]!).toUInt32
      if tb == TAG_REC then
        match recFind arena pb (arena.recCount pb) a 0 with
        | some v =>
          let (t, p) := cellFromRef arena v
          go prog req store seed res hnd hsp err fuel (pc+1) sp (tags.set! (sp-1) t) (pays.set! (sp-1) p) arena
        | none => throw% .attrDoesNotExist
      else if tb == TAG_UID then
        let ty := arena.readUidType pb; let eid := arena.readUidEid pb
        if !(store.exists? ty eid) then throw% .entityDoesNotExist
        else match store.attrRef? ty eid a with
          | some sr =>
            let st := store.arena.tag sr
            if st == TAG_BOOL then
              go prog req store seed res hnd hsp err fuel (pc+1) sp (tags.set! (sp-1) TAG_BOOL) (pays.set! (sp-1) (if store.arena.readBool sr then 1 else 0)) arena
            else if isNum st then
              go prog req store seed res hnd hsp err fuel (pc+1) sp (tags.set! (sp-1) st) (pays.set! (sp-1) (store.arena.readInt sr).toUInt64) arena
            else
              match copyValue (store.arena.size * store.arena.size + 1) store.arena sr arena with
              | some (a2, r) =>
                if a2.fits then
                  go prog req store seed res hnd hsp err fuel (pc+1) sp (tags.set! (sp-1) st) (pays.set! (sp-1) r.toUInt64) a2
                else (.outOfMemory, a2)
              | none => (.outOfFuel, default)   -- unreachable; see `ldvar_`
          | none => throw% .attrDoesNotExist
      else throw% .typeError
    | .hasatr a =>
      let tb := tags.get! (sp-1); let pb := (pays[sp-1]!).toUInt32
      if tb == TAG_REC then
        let b := (recFind arena pb (arena.recCount pb) a 0).isSome
        go prog req store seed res hnd hsp err fuel (pc+1) sp (tags.set! (sp-1) TAG_BOOL) (pays.set! (sp-1) (if b then 1 else 0)) arena
      else if tb == TAG_UID then
        let b := store.hasAttr (arena.readUidType pb) (arena.readUidEid pb) a
        go prog req store seed res hnd hsp err fuel (pc+1) sp (tags.set! (sp-1) TAG_BOOL) (pays.set! (sp-1) (if b then 1 else 0)) arena
      else throw% .typeError
    | .hasatc a as =>
      let tb := tags.get! (sp-1); let pb := (pays[sp-1]!).toUInt32
      let b := hasAttrChainP arena store tb pb (a :: as)
      go prog req store seed res hnd hsp err fuel (pc+1) sp (tags.set! (sp-1) TAG_BOOL) (pays.set! (sp-1) (if b then 1 else 0)) arena
    | .mkset_ n =>
      let (a, refs) := collectRefsP arena tags pays (sp - n) n []
      match dedupRefs (a.size * a.size + 1) a refs with
      | none => if a.fits then (.outOfFuel, a) else (.outOfMemory, a)
      | some refs =>
        let (a2, r) := a.pushSet refs
        if a2.fits then
          go prog req store seed res hnd hsp err fuel (pc+1) (sp-n+1) (tags.set! (sp-n) TAG_SET) (pays.set! (sp-n) r.toUInt64) a2
        else (.outOfMemory, a2)
    | .mkrec_ keys =>
      let n := keys.length
      let (a, fields) := buildRecFieldsP arena tags pays keys (sp - n)
      let (a2, r) := a.pushRec fields
      if a2.fits then
        go prog req store seed res hnd hsp err fuel (pc+1) (sp-n+1) (tags.set! (sp-n) TAG_REC) (pays.set! (sp-n) r.toUInt64) a2
      else (.outOfMemory, a2)
    | .dtoffs =>
      let d := (pays[sp-1]!).toInt64; let dt := (pays[sp-2]!).toInt64
      match dt.add? d with
      | some r => go prog req store seed res hnd hsp err fuel (pc+1) (sp-1) (tags.set! (sp-2) TAG_DT) (pays.set! (sp-2) r.toUInt64) arena
      | none => throw% .extensionError
    | .dtsinc =>
      let d2 := (pays[sp-1]!).toInt64; let d1 := (pays[sp-2]!).toInt64
      match d1.sub? d2 with
      | some r => go prog req store seed res hnd hsp err fuel (pc+1) (sp-1) (tags.set! (sp-2) TAG_DUR) (pays.set! (sp-2) r.toUInt64) arena
      | none => throw% .extensionError
    | .declss =>
      let j := (pays[sp-1]!).toInt64; let i := (pays[sp-2]!).toInt64
      go prog req store seed res hnd hsp err fuel (pc+1) (sp-1) (tags.set! (sp-2) TAG_BOOL) (pays.set! (sp-2) (if i < j then 1 else 0)) arena
    | .decleq =>
      let j := (pays[sp-1]!).toInt64; let i := (pays[sp-2]!).toInt64
      go prog req store seed res hnd hsp err fuel (pc+1) (sp-1) (tags.set! (sp-2) TAG_BOOL) (pays.set! (sp-2) (if i ≤ j then 1 else 0)) arena
    | .decgtr =>
      let j := (pays[sp-1]!).toInt64; let i := (pays[sp-2]!).toInt64
      go prog req store seed res hnd hsp err fuel (pc+1) (sp-1) (tags.set! (sp-2) TAG_BOOL) (pays.set! (sp-2) (if i > j then 1 else 0)) arena
    | .decgeq =>
      let j := (pays[sp-1]!).toInt64; let i := (pays[sp-2]!).toInt64
      go prog req store seed res hnd hsp err fuel (pc+1) (sp-1) (tags.set! (sp-2) TAG_BOOL) (pays.set! (sp-2) (if i ≥ j then 1 else 0)) arena
    | .dumsec =>
      go prog req store seed res hnd hsp err fuel (pc+1) sp (tags.set! (sp-1) TAG_INT) pays arena
    | .dusecs =>
      go prog req store seed res hnd hsp err fuel (pc+1) sp (tags.set! (sp-1) TAG_INT) (pays.set! (sp-1) ((pays[sp-1]!).toInt64 / 1000).toUInt64) arena
    | .dumins =>
      go prog req store seed res hnd hsp err fuel (pc+1) sp (tags.set! (sp-1) TAG_INT) (pays.set! (sp-1) ((pays[sp-1]!).toInt64 / 60000).toUInt64) arena
    | .duhour =>
      go prog req store seed res hnd hsp err fuel (pc+1) sp (tags.set! (sp-1) TAG_INT) (pays.set! (sp-1) ((pays[sp-1]!).toInt64 / 3600000).toUInt64) arena
    | .dudays =>
      go prog req store seed res hnd hsp err fuel (pc+1) sp (tags.set! (sp-1) TAG_INT) (pays.set! (sp-1) ((pays[sp-1]!).toInt64 / 86400000).toUInt64) arena
    | .dttime =>
      go prog req store seed res hnd hsp err fuel (pc+1) sp (tags.set! (sp-1) TAG_DUR) (pays.set! (sp-1) (timeOfDay (pays[sp-1]!).toInt64).toUInt64) arena
    | .dtdate =>
      match dateFloor? (pays[sp-1]!).toInt64 with
      | some r => go prog req store seed res hnd hsp err fuel (pc+1) sp tags (pays.set! (sp-1) r.toUInt64) arena
      | none => throw% .extensionError
    | .ipisv4 =>
      let b := !arena.ipIsV6 (pays[sp-1]!).toUInt32
      go prog req store seed res hnd hsp err fuel (pc+1) sp (tags.set! (sp-1) TAG_BOOL) (pays.set! (sp-1) (if b then 1 else 0)) arena
    | .ipisv6 =>
      let b := arena.ipIsV6 (pays[sp-1]!).toUInt32
      go prog req store seed res hnd hsp err fuel (pc+1) sp (tags.set! (sp-1) TAG_BOOL) (pays.set! (sp-1) (if b then 1 else 0)) arena
    | .iploop =>
      let b := ipIsLoopback arena (pays[sp-1]!).toUInt32
      go prog req store seed res hnd hsp err fuel (pc+1) sp (tags.set! (sp-1) TAG_BOOL) (pays.set! (sp-1) (if b then 1 else 0)) arena
    | .ipmcst =>
      let b := ipIsMulticast arena (pays[sp-1]!).toUInt32
      go prog req store seed res hnd hsp err fuel (pc+1) sp (tags.set! (sp-1) TAG_BOOL) (pays.set! (sp-1) (if b then 1 else 0)) arena
    | .iprnge n =>
      let b := ipInRangeAny arena (pays[sp-n]!).toUInt32 pays (sp-n+1) (n-1)
      go prog req store seed res hnd hsp err fuel (pc+1) (sp-n+1) (tags.set! (sp-n) TAG_BOOL) (pays.set! (sp-n) (if b then 1 else 0)) arena
    | .errhlt e => throw% e
    | .dupcel k =>
      go prog req store seed res hnd hsp err fuel (pc+1) (sp+1) (tags.set! sp (tags.get! (sp-1-k))) (pays.set! sp pays[sp-1-k]!) arena
    | .nipcel =>
      go prog req store seed res hnd hsp err fuel (pc+1) (sp-1) (tags.set! (sp-2) (tags.get! (sp-1))) (pays.set! (sp-2) pays[sp-1]!) arena
    | .retval => (.ok (tags.get! (sp-1)) (pays[sp-1]!), arena)
    | .setres k =>
      go prog req store seed (res.set! k (if pays[sp-1]! != 0 then 1 else 0)) hnd hsp err fuel (pc+1) (sp-1) tags pays arena
    | .seterr k => go prog req store seed (res.set! k err) hnd hsp err fuel (pc+1) sp tags pays arena
    | .trybeg t => go prog req store seed res (t+1) sp err fuel (pc+1) sp tags pays arena
    | .tryend =>
      go prog req store seed res 0 0 err fuel (pc+1) sp tags pays (if sp == 0 then seed else arena)
    | .pickst d =>
      go prog req store seed res hnd hsp err fuel (pc+1) (sp+1) (tags.set! sp (tags.get! d)) (pays.set! sp pays[d]!) arena
    | .haltpg => (.done res, arena)
termination_by fuel

/-- The literal bytes of a program with the literal arena `seed`
    (`Exec/Limits.lean`). -/
public def litBytes (prog : PProgram) (seed : Arena) : Nat :=
  prog.foldl (fun n i => match i with | .mkrec_ ks => n + keysBytes ks | _ => n) seed.size

/-- The program and its literal arena are within the limits of every runtime
    (`Exec/Limits.lean`). -/
public def withinLimits (prog : PProgram) (seed : Arena) : Bool :=
  prog.size ≤ instrMax && litBytes prog seed ≤ litMax

/-- Run a packed program with `nres` result slots from the seeded arena;
    returns the terminal outcome and the final arena. A program beyond the
    limits (`withinLimits`) halts with `outOfMemory` before its first
    instruction. Arena refs are `UInt32` offsets, so a run also halts with
    `outOfMemory` when the arena reaches `UInt32.size` bytes: here for the
    seeded arena, and in `go` after each
    instruction that grows the arena (`ldvar_`, `setcon`, the store copy of
    `gettag`/`getatr`, `mkset_`, `mkrec_`). The arena goes back to `seed` (the
    literals) when the stack is empty at a `tryend`, or at a catch to a handler
    at height 0: no cell refers to what was appended since. -/
public def runProgFull (prog : PProgram) (nres : Nat) (req : Request) (store : Store) (seed : Arena) :
    POutcome × Arena :=
  let cap := stackCap prog
  if seed.fits && withinLimits prog seed then
    go prog req store seed (Array.replicate nres 0) 0 0 0 (fuelBound prog) 0 0
      (ByteArray.mk (Array.replicate cap 0)) (Array.replicate cap 0) seed
  else (.outOfMemory, seed)

/-- Run a single-expression program (`compile`, ending in `retval`). -/
public def runFull (prog : PProgram) (req : Request) (store : Store) (seed : Arena) : POutcome × Arena :=
  runProgFull prog 0 req store seed

/-- Run a packed program, returning only the terminal outcome. -/
public def run (prog : PProgram) (req : Request) (store : Store) (seed : Arena) : POutcome :=
  (runFull prog req store seed).1

end Cedarx.Packed
