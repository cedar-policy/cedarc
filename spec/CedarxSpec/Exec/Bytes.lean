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
  CedarxSpec.Exec.Bytes — little-endian readers/writers over
  `ByteArray`, the primitive layer of the packed runtime.

  All multi-byte integers are little-endian. Writers append to the end of a
  `ByteArray` and are meant to be used on a *uniquely owned* buffer so Lean's
  backend performs the `push`/`set!` in place (refcount 1 ⇒ no copy). The hot
  path threads one buffer linearly and never holds a second reference, so these
  compile to pointer stores.

  Readers take an absolute byte offset. They are `@[inline]` so they fold into
  callers as a few `lean_byte_array_uget`/shift/or operations rather than a call.
-/
module

namespace Cedarx.Packed

/-! ### Writers (append to a uniquely-owned buffer) -/

@[inline] public def pushU8 (b : ByteArray) (v : UInt8) : ByteArray :=
  b.push v

@[inline] public def pushU32 (b : ByteArray) (v : UInt32) : ByteArray :=
  let b := b.push (v.toUInt8)
  let b := b.push ((v >>> 8).toUInt8)
  let b := b.push ((v >>> 16).toUInt8)
  b.push ((v >>> 24).toUInt8)

@[inline] public def pushU64 (b : ByteArray) (v : UInt64) : ByteArray :=
  let b := b.push (v.toUInt8)
  let b := b.push ((v >>> 8).toUInt8)
  let b := b.push ((v >>> 16).toUInt8)
  let b := b.push ((v >>> 24).toUInt8)
  let b := b.push ((v >>> 32).toUInt8)
  let b := b.push ((v >>> 40).toUInt8)
  let b := b.push ((v >>> 48).toUInt8)
  b.push ((v >>> 56).toUInt8)

@[inline] public def pushI64 (b : ByteArray) (v : Int64) : ByteArray :=
  pushU64 b v.toUInt64

/-- Append raw bytes (e.g. a UTF-8 string body). -/
@[inline] public def pushBytes (b : ByteArray) (bs : ByteArray) : ByteArray :=
  b ++ bs

/-! ### Overwriting writers (patch a reserved slot) -/

@[inline] public def setU32 (b : ByteArray) (off : Nat) (v : UInt32) : ByteArray :=
  let b := b.set! off (v.toUInt8)
  let b := b.set! (off + 1) ((v >>> 8).toUInt8)
  let b := b.set! (off + 2) ((v >>> 16).toUInt8)
  b.set! (off + 3) ((v >>> 24).toUInt8)

/-! ### Readers (absolute offset) -/

@[inline] public def readU8 (b : ByteArray) (off : Nat) : UInt8 :=
  b.get! off

@[inline] public def readU32 (b : ByteArray) (off : Nat) : UInt32 :=
  (b.get! off).toUInt32
  ||| ((b.get! (off + 1)).toUInt32 <<< 8)
  ||| ((b.get! (off + 2)).toUInt32 <<< 16)
  ||| ((b.get! (off + 3)).toUInt32 <<< 24)

@[inline] public def readU64 (b : ByteArray) (off : Nat) : UInt64 :=
  (b.get! off).toUInt64
  ||| ((b.get! (off + 1)).toUInt64 <<< 8)
  ||| ((b.get! (off + 2)).toUInt64 <<< 16)
  ||| ((b.get! (off + 3)).toUInt64 <<< 24)
  ||| ((b.get! (off + 4)).toUInt64 <<< 32)
  ||| ((b.get! (off + 5)).toUInt64 <<< 40)
  ||| ((b.get! (off + 6)).toUInt64 <<< 48)
  ||| ((b.get! (off + 7)).toUInt64 <<< 56)

@[inline] public def readI64 (b : ByteArray) (off : Nat) : Int64 :=
  (readU64 b off).toInt64

/-- Compare `len` bytes of `b` starting at `off` against all of `needle`. Used
    for string/UID identity in the entity store without materializing a
    `String`. Total: decreasing on `len - i`. -/
public def bytesEqFrom (b : ByteArray) (off len i : Nat) (needle : ByteArray) : Bool :=
  if _h : i >= len then true
  else if b.get! (off + i) == needle.get! i then bytesEqFrom b off len (i + 1) needle
  else false
termination_by len - i
decreasing_by simp_wf; omega

@[inline] public def bytesEq (b : ByteArray) (off len : Nat) (needle : ByteArray) : Bool :=
  if len != needle.size then false
  else bytesEqFrom b off len 0 needle

end Cedarx.Packed
