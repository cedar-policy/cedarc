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
  CedarcSpec.Exec.Read — a byte reader for the formats `cedarc` writes: the
  compiled schema (`Exec/SchemaDecode.lean`) and the compiled policy set it relinks.

  A reader is a function of the byte offset that returns a value and the next
  offset, or an error. Integers are little-endian, as `Cedarx.Packed.pushU32`
  writes them. The readers are plain recursive definitions, so that the proofs
  (`Thm/Read.lean`) can unfold them.
-/
module

public import CedarxSpec.Exec.Bytes

namespace Cedarc.Read

/-- A reader: the state is the byte offset. -/
public abbrev R := StateT Nat (Except String)

public def u8 (b : ByteArray) : R UInt8 := fun p =>
  if h : p < b.size then .ok (b[p], p + 1)
  else .error s!"truncated at byte {p}"

public def u32 (b : ByteArray) : R Nat := fun p =>
  if p + 4 ≤ b.size then .ok ((Cedarx.Packed.readU32 b p).toNat, p + 4)
  else .error s!"truncated at byte {p}: a u32 expected"

public def bytes (b : ByteArray) (n : Nat) : R ByteArray := fun p =>
  if p + n ≤ b.size then .ok (b.extract p (p + n), p + n)
  else .error s!"truncated at byte {p}: {n} bytes expected"

/-- A `u32` length, then that many bytes of UTF-8. -/
public def str (b : ByteArray) : R String := do
  let n ← u32 b
  let p ← get
  match String.fromUTF8? (← bytes b n) with
  | some s => pure s
  | none => throw s!"string at byte {p} is not UTF-8"

/-- `n` items. -/
public def items {α} (f : R α) : Nat → R (List α)
  | 0 => pure []
  | n + 1 => do
    let x ← f
    let xs ← items f n
    pure (x :: xs)

/-- A list: a `u32` count, then the items. -/
public def list {α} (b : ByteArray) (f : R α) : R (List α) := do
  let n ← u32 b
  items f n

/-- The offset is the end of `b`. -/
public def atEnd (b : ByteArray) : R Unit := fun p =>
  if p = b.size then .ok ((), p)
  else .error s!"{b.size - p} trailing bytes at byte {p}"

end Cedarc.Read
