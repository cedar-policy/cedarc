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
  CedarxSpec.Exec.Arena — flat byte arena with integer offsets.

  One append-only `ByteArray`. Every value lives at a byte offset; a `Ref` is
  that `UInt32` offset. `VCorr` (`Thm/VM/ValCorr.lean`) relates a ref to the
  Cedar `Value` it holds.

  Value layout (tag byte then payload, all LE):
    tag 0 bool : [u8]
    tag 1 int  : [i64]
    tag 2 str  : [u32 len][len bytes]
    tag 3 uid  : [u32 tlen][tlen bytes][u32 elen][elen bytes]   (type is `encName ty`)
    tag 4 set  : [u32 count][count × u32 elem_ref]
    tag 5 rec  : [u32 count][count × (u32 key_ref, u32 val_ref)]   (key_ref → str)
    tag 6 ip   : [u8 v6][u8 prefix][u64 hi][u64 lo]
                 v6 is 0 for IPv4, 1 for IPv6. prefix is the prefix length, with
                 "no prefix" stored as the address width (32 or 128), so the
                 encoding is injective. The address is a 128-bit (hi, lo) pair;
                 IPv4 uses hi = 0 and the low 32 bits of lo.
    tag 7 decimal  : [i64]        -- the count of 1/10000
    tag 8 datetime : [i64]        -- milliseconds since the Unix epoch
    tag 9 duration : [i64]        -- milliseconds

  Tags 1, 7, 8 and 9 are the numbers (`isNum`): their payload is one `i64`,
  and on the stack they are held inline, as `int` is.

  The buffer is threaded linearly and kept uniquely owned, so appends mutate in
  place (refcount 1).
-/
module

public import CedarxSpec.Exec.Bytes
public import Cedar.Spec.Value
public import Cedar.Spec.Ext

namespace Cedarx.Packed

open Cedar.Spec
open Cedar.Data

/-- A reference into the arena: an absolute byte offset. -/
public abbrev Ref := UInt32

public abbrev TAG_BOOL : UInt8 := 0
public abbrev TAG_INT  : UInt8 := 1
public abbrev TAG_STR  : UInt8 := 2
public abbrev TAG_UID  : UInt8 := 3
public abbrev TAG_SET  : UInt8 := 4
public abbrev TAG_REC  : UInt8 := 5
public abbrev TAG_IP   : UInt8 := 6
public abbrev TAG_DEC  : UInt8 := 7
public abbrev TAG_DT   : UInt8 := 8
public abbrev TAG_DUR  : UInt8 := 9

/-- The tags whose payload is one `Int64`: `int`, `decimal`, `datetime` and
    `duration`. -/
@[expose, inline] public def isNum (t : UInt8) : Bool :=
  t == TAG_INT || t == TAG_DEC || t == TAG_DT || t == TAG_DUR

/-- The arena: a flat byte buffer. `data.size` is the append cursor. -/
public structure Arena where
  data : ByteArray := ByteArray.emptyWithCapacity 256
deriving Inhabited

namespace Arena

@[inline] public def size (a : Arena) : Nat := a.data.size

/-- Arena refs are `UInt32` offsets: an arena of `UInt32.size` bytes or more is
    out of memory for the VM. Stated as `≤ 2^32 - 1` rather than
    `< UInt32.size`: Lean emits a Nat literal of `2^32` or more as a string
    parsed at run time (`lean_cstr_to_nat`) on every evaluation, which cost
    8–17% on the benchmarks. -/
@[inline] public def fits (a : Arena) : Bool := a.size ≤ 4294967295

/-! ### Appenders — each returns the new arena and the `Ref` of what was written -/

@[inline] public def pushBool (a : Arena) (v : Bool) : Arena × Ref :=
  let off := a.data.size
  let d := pushU8 a.data TAG_BOOL
  let d := pushU8 d (if v then 1 else 0)
  ({ data := d }, off.toUInt32)

/-- A number of tag `t` (`isNum t`). -/
@[inline] public def pushNum (a : Arena) (t : UInt8) (v : Int64) : Arena × Ref :=
  let off := a.data.size
  let d := pushU8 a.data t
  let d := pushI64 d v
  ({ data := d }, off.toUInt32)

@[inline] public def pushInt (a : Arena) (v : Int64) : Arena × Ref := a.pushNum TAG_INT v

@[inline] public def pushStr (a : Arena) (s : String) : Arena × Ref :=
  let off := a.data.size
  let bytes := s.toUTF8
  let d := pushU8 a.data TAG_STR
  let d := pushU32 d bytes.size.toUInt32
  let d := pushBytes d bytes
  ({ data := d }, off.toUInt32)

@[inline] public def pushUid (a : Arena) (ty eid : String) : Arena × Ref :=
  let off := a.data.size
  let tb := ty.toUTF8
  let eb := eid.toUTF8
  let d := pushU8 a.data TAG_UID
  let d := pushU32 d tb.size.toUInt32
  let d := pushBytes d tb
  let d := pushU32 d eb.size.toUInt32
  let d := pushBytes d eb
  ({ data := d }, off.toUInt32)

@[inline] public def pushIp (a : Arena) (v6 : Bool) (pre : UInt8) (hi lo : UInt64) : Arena × Ref :=
  let off := a.data.size
  let d := pushU8 a.data TAG_IP
  let d := pushU8 d (if v6 then 1 else 0)
  let d := pushU8 d pre
  let d := pushU64 d hi
  let d := pushU64 d lo
  ({ data := d }, off.toUInt32)

/-- Write a set from element refs already resident in the arena. -/
public def pushSet (a : Arena) (elems : List Ref) : Arena × Ref :=
  let off := a.data.size
  let d := pushU8 a.data TAG_SET
  let d := pushU32 d elems.length.toUInt32
  let d := elems.foldl (fun d r => pushU32 d r) d
  ({ data := d }, off.toUInt32)

/-- Write a record from (key-ref, value-ref) pairs. -/
public def pushRec (a : Arena) (fields : List (Ref × Ref)) : Arena × Ref :=
  let off := a.data.size
  let d := pushU8 a.data TAG_REC
  let d := pushU32 d fields.length.toUInt32
  let d := fields.foldl (fun d (k, v) => pushU32 (pushU32 d k) v) d
  ({ data := d }, off.toUInt32)

/-! ### Readers -/

@[inline] public def tag (a : Arena) (r : Ref) : UInt8 := readU8 a.data r.toNat

@[inline] public def readBool (a : Arena) (r : Ref) : Bool := readU8 a.data (r.toNat + 1) != 0
@[inline] public def readInt  (a : Arena) (r : Ref) : Int64 := readI64 a.data (r.toNat + 1)

@[inline] public def ipIsV6 (a : Arena) (r : Ref) : Bool := readU8 a.data (r.toNat + 1) != 0
@[inline] public def ipPre  (a : Arena) (r : Ref) : UInt8 := readU8 a.data (r.toNat + 2)
@[inline] public def ipHi   (a : Arena) (r : Ref) : UInt64 := readU64 a.data (r.toNat + 3)
@[inline] public def ipLo   (a : Arena) (r : Ref) : UInt64 := readU64 a.data (r.toNat + 11)

/-- A string body as a (offset, len) view into the buffer. -/
@[inline] public def strView (a : Arena) (r : Ref) : Nat × Nat :=
  let len := (readU32 a.data (r.toNat + 1)).toNat
  (r.toNat + 5, len)

/-- UID type and eid as (offset, len) views. -/
@[inline] public def uidTypeView (a : Arena) (r : Ref) : Nat × Nat :=
  let tlen := (readU32 a.data (r.toNat + 1)).toNat
  (r.toNat + 5, tlen)

@[inline] public def uidEidView (a : Arena) (r : Ref) : Nat × Nat :=
  let tlen := (readU32 a.data (r.toNat + 1)).toNat
  let eoff := r.toNat + 5 + tlen
  let elen := (readU32 a.data eoff).toNat
  (eoff + 4, elen)

@[inline] public def setCount (a : Arena) (r : Ref) : Nat := (readU32 a.data (r.toNat + 1)).toNat
/-- The ref of set element `i`. -/
@[inline] public def setElem (a : Arena) (r : Ref) (i : Nat) : Ref :=
  readU32 a.data (r.toNat + 5 + i * 4)

@[inline] public def recCount (a : Arena) (r : Ref) : Nat := (readU32 a.data (r.toNat + 1)).toNat
/-- The (key-ref, value-ref) of record field `i`. -/
@[inline] public def recField (a : Arena) (r : Ref) (i : Nat) : Ref × Ref :=
  let base := r.toNat + 5 + i * 8
  (readU32 a.data base, readU32 a.data (base + 4))

/-- Materialize a string body into a `String` (used only off the hot path, e.g.
    tag names for store lookups). -/
public def readStr (a : Arena) (r : Ref) : String :=
  let (off, len) := a.strView r
  String.fromUTF8! (a.data.extract off (off + len))

public def readUidType (a : Arena) (r : Ref) : String :=
  let (off, len) := a.uidTypeView r
  String.fromUTF8! (a.data.extract off (off + len))

public def readUidEid (a : Arena) (r : Ref) : String :=
  let (off, len) := a.uidEidView r
  String.fromUTF8! (a.data.extract off (off + len))

end Arena

/-- The packed fields `(v6, prefix, hi, lo)` of a spec IP value. Off the hot
    path: used only when erasing values and seeding literals. -/
public def ipFields : IPAddr → Bool × UInt8 × UInt64 × UInt64
  | .V4 c => (false, c.pre.toNat.toUInt8, 0, c.addr.toNat.toUInt64)
  | .V6 c => (true, c.pre.toNat.toUInt8, (c.addr.toNat >>> 64).toUInt64, c.addr.toNat.toUInt64)

/-- Append a spec IP value. -/
public def Arena.pushIpNet (a : Arena) (ip : IPAddr) : Arena × Ref :=
  let (v6, pre, hi, lo) := ipFields ip
  a.pushIp v6 pre hi lo

/-! ### Entity-type names as strings

The arena and the store hold an entity type as one string. Cedar's own
`toString` (`A::B`) is not injective on the Lean `Name` type, where a component
may contain `:` (`{path := ["A"], id := "B"}` and `{path := [], id := "A::B"}`
both print `A::B`), so it would make distinct types compare equal. `encName`
doubles every `:` inside a component and separates components with `:/`, which
is injective (`Thm/VM/NameEnc.lean`). A component without `:` — every Cedar
identifier — is used as is, so for an un-namespaced type `encName` returns the
`id` string itself. -/

/-- Double every `:`. -/
public def escChars : List Char → List Char
  | [] => []
  | c :: cs => if c = ':' then ':' :: ':' :: escChars cs else c :: escChars cs

/-- Escape one name component; unchanged (no copy) when it has no `:`. -/
public def escComp (s : String) : String :=
  if s.contains ':' then String.ofList (escChars s.toList) else s

/-- Escaped components joined with `:/`, then the escaped `id`. -/
public def encComps : List String → String → String
  | [], id => escComp id
  | p :: ps, id => escComp p ++ ":/" ++ encComps ps id

/-- The arena/store string of an entity type. -/
public def encName (n : Name) : String := encComps n.path n.id

/-- The inverse of `encName` (`decName_encName`, `Thm/VM/NameEnc.lean`): `::` is
    a `:` of a component, `:/` ends a component; any other `:` is rejected. -/
public def decName (s : String) : Option Name :=
  let rec go : List Char → List Char → List String → Option Name
    | [], cur, acc => some { id := String.ofList cur.reverse, path := acc.reverse }
    | ':' :: ':' :: cs, cur, acc => go cs (':' :: cur) acc
    | ':' :: '/' :: cs, cur, acc => go cs [] (String.ofList cur.reverse :: acc)
    | ':' :: _, _, _ => none
    | c :: cs, cur, acc => go cs (c :: cur) acc
  go s.toList [] []

/-! ### Erasing a spec `Value` into the packed arena -/

/- Write a spec `Value` into the packed arena, threading the buffer. Every kind
   of value has its own tag.

   Total: the recursion is on the spec `Value`, an inductive. We destructure
   `.set (.mk vs)` / `.record (.mk kvs)` so the element list `vs`/`kvs` is a
   genuine sub-term, and recurse into `eraseP` only on list members. The measure
   is `sizeOf` of the value / list, mirroring `Value.lt` in the Cedar spec
   (`Cedar/Spec/Value.lean`). No arena invariant is needed — erasure reads the
   spec value, not the arena. -/
mutual
public def eraseP (a : Arena) : Value → Option (Arena × Ref)
  | .prim (.bool b)        => some (a.pushBool b)
  | .prim (.int i)         => some (a.pushInt i)
  | .prim (.string s)      => some (a.pushStr s)
  | .prim (.entityUID uid) => some (a.pushUid (encName uid.ty) uid.eid)
  | .ext (.decimal d)      => some (a.pushNum TAG_DEC d)
  | .ext (.datetime dt)    => some (a.pushNum TAG_DT dt.val)
  | .ext (.duration dur)   => some (a.pushNum TAG_DUR dur.val)
  | .ext (.ipaddr ip)      => some (a.pushIpNet ip)
  | .set (.mk vs)          => do
      let (a, refs) ← eraseListP a vs
      some (a.pushSet refs)
  | .record (.mk kvs)      => do
      let (a, fields) ← eraseFieldsP a kvs
      some (a.pushRec fields)

public def eraseListP (a : Arena) : List Value → Option (Arena × List Ref)
  | []      => some (a, [])
  | v :: vs => do
      let (a, r)  ← eraseP a v
      let (a, rs) ← eraseListP a vs
      some (a, r :: rs)

public def eraseFieldsP (a : Arena) : List (String × Value) → Option (Arena × List (Ref × Ref))
  | []            => some (a, [])
  | (k, v) :: kvs => do
      let (a, kr) := a.pushStr k
      let (a, vr) ← eraseP a v
      let (a, rest) ← eraseFieldsP a kvs
      some (a, (kr, vr) :: rest)
end

end Cedarx.Packed

namespace Cedarx

open Cedar.Spec Cedarx.Packed

/-- The kinds of extension values that are an `Int64`. -/
public inductive NumKind where
  | decimal
  | datetime
  | duration
deriving Repr, Inhabited, DecidableEq

/-- The Cedar value of a number of kind `k`. -/
@[expose] public def NumKind.value : NumKind → Int64 → Value
  | .decimal, i => .ext (.decimal i)
  | .datetime, i => .ext (.datetime ⟨i⟩)
  | .duration, i => .ext (.duration ⟨i⟩)

/-- The tag of a number kind. -/
@[expose] public def NumKind.tag : NumKind → UInt8
  | .decimal => TAG_DEC
  | .datetime => TAG_DT
  | .duration => TAG_DUR

end Cedarx
