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

import CedarxProofs.ProtoUtf8

/-!
# The fragment of the protobuf `Entities` message that the loader accepts: wire format

`Cedarx.Proto.entities` (`spec/CedarxProto/Entities.lean`) decodes every message `CedarProto`
decodes. `proto::load_entities` accepts a subset (the header of `kernel/src/proto.rs`). The
functions of this file and of `ProtoStrictName.lean` and the files after it describe that subset
by pure functions on the bytes of the input: each is the Lean counterpart of the Rust function of
the same name, returns `none` where the Rust function returns `Err`, and takes the input as a
`ByteArray` (`sBytes` of the slice). The completeness theorems say that the Rust function returns
`ok (.Ok _)` with the same position and value whenever the Lean function returns `some`.

This file: `varint`, `tag`, `len`, `sub`, `string`, `skip`.
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Proto.Thm
open _root_.Proto

namespace CedarxProofs.ProtoStrict

open CedarxProofs.ProtoWire CedarxProofs.Utf8 CedarxProofs.ProtoUtf8

open private parse_uint64_helper from Protobuf.Varint

/-- The byte at `i`. -/
def rd (d : ByteArray) (i : Nat) : UInt8 := d.get! i

/-- The low 32 bits of a varint. -/
def lo32 (n : UInt64) : UInt32 := n.toUInt32

/-- The varint at `i` in `d[..e]` (`proto::varint_loop`): the value and the position after. -/
def varintGo (d : ByteArray) (e : Nat) : Nat → UInt64 → Nat → Option (UInt64 × Nat)
  | k, n, i =>
    if k < 10 then
      if e ≤ i then none
      else
        let c := rd d i
        let n1 := n ||| (clear_msb8 c).toUInt64 <<< (7 * k.toUInt64)
        if msb_set8 c then varintGo d e (k + 1) n1 (i + 1) else some (n1, i + 1)
    else none
termination_by k _ _ => 10 - k

theorem varintGo_bound (d : ByteArray) (e k : Nat) (n : UInt64) (i : Nat) (v : UInt64) (q : Nat)
    (h : varintGo d e k n i = some (v, q)) : i < q ∧ q ≤ e := by
  rw [varintGo] at h
  by_cases hk : k < 10
  · simp only [hk, ↓reduceIte] at h
    by_cases hi : e ≤ i
    · simp [hi] at h
    · simp only [hi, ↓reduceIte] at h
      by_cases hm : msb_set8 (rd d i) = true
      · simp only [hm, ↓reduceIte] at h
        have := varintGo_bound d e _ _ _ v q h
        omega
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        omega
  · simp [hk] at h
termination_by 10 - k

def varint (d : ByteArray) (p e : Nat) : Option (UInt64 × Nat) := varintGo d e 0 0 p

/-- The tag at `p` in `d[..e]`: field number, wire type and the position after. -/
theorem varint_bound {d : ByteArray} {p e : Nat} {v : UInt64} {q : Nat}
    (h : varint d p e = some (v, q)) : p < q ∧ q ≤ e := varintGo_bound d e 0 0 p v q h

def tag (d : ByteArray) (p e : Nat) : Option (Nat × Nat × Nat) :=
  match varint d p e with
  | none => none
  | some (v, q) =>
    let w := lo32 v
    let wt := (w &&& 7).toNat
    if wt = 0 ∨ wt = 1 ∨ wt = 2 ∨ wt = 5 then some ((w >>> 3).toNat, wt, q) else none

/-- A length-delimited payload `o..q` of the field whose length starts at `p`. -/
def len (d : ByteArray) (p e : Nat) : Option (Nat × Nat) :=
  match varint d p e with
  | none => none
  | some (v, o) =>
    let w := lo32 v
    if 0x80000000 ≤ w.toNat then none
    else if e - o < w.toNat then none
    else some (o, o + w.toNat)

def sub (d : ByteArray) (p e wt : Nat) : Option (Nat × Nat) :=
  if wt = 2 then len d p e else none

def string (d : ByteArray) (p e wt : Nat) : Option (Nat × Nat) :=
  match sub d p e wt with
  | none => none
  | some (o, q) => if (d.extract o q).validateUTF8 then some (o, q) else none

def skip (d : ByteArray) (p e wt : Nat) : Option Nat :=
  if wt = 0 then (varint d p e).map (·.2)
  else if wt = 1 then (if e - p < 8 then none else some (p + 8))
  else if wt = 5 then (if e - p < 4 then none else some (p + 4))
  else if wt = 2 then (len d p e).map (·.2)
  else none

theorem rd_sBytes (b : Slice Std.U8) (i : Nat) (h : i < b.length) :
    rd (sBytes b) i = toU8 b.val[i] := by
  unfold rd
  have h' : i < (sBytes b).size := by rw [sBytes_size]; exact h
  rw [← sBytes_getElem b i h]
  simp [ByteArray.get!, ByteArray.getElem_eq_getElem_data, h']

end CedarxProofs.ProtoStrict
