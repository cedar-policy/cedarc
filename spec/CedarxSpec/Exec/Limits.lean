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
  CedarxSpec.Exec.Limits — the size limits of a compiled policy set
  (`docs/BYTECODE_DESIGN.md` §4.5). Every runtime accepts the programs and
  links within them; the Rust runtime (`cedarx/kernel`) rejects the others
  when it loads the compiled policy set.

  * `litMax`, `2^30`: the literal bytes of a program (`litBytes`,
    `Exec/VM.lean`): its literal arena, plus `5 + n` for each distinct key of
    each `mkrec_`, `n` the key's length in UTF-8 (`keysBytes`). The Rust
    runtime appends these keys to the literal arena as `str` values.
  * `instrMax`, `2^32 - 2`: the instructions of a program.
  * `linkUidsMax`, `2^30 - 1`: the slot uids of a link in the layout of the
    arena (`uidsBytes`).
  * `policySetMax`, `2^30`: the bytes of the whole compiled policy set. The
    writer (`Wire.encodePolicySet`) and the relink (`compileRelink`) reject a
    larger output, and `Cli/Decode.lean` a larger input.

  The Lean VM returns `outOfMemory` on a program beyond `litMax` or
  `instrMax` (`runProgFull`). `Cli/Decode.lean` rejects a compiled policy set with such
  a program or with a link beyond `linkUidsMax`.
-/
module

public import CedarxSpec.Exec.Arena

namespace Cedarx.Packed

open Cedar.Spec

public def litMax : Nat := 1073741824

public def instrMax : Nat := 4294967294

public def linkUidsMax : Nat := 1073741823

public def policySetMax : Nat := 1073741824

/-- The bytes the keys of an `mkrec_` take in the literal arena: a tag, a
    `u32` length and the key's bytes, for the first occurrence of each key. -/
public def keysBytes (ks : List (Option String)) : Nat :=
  go [] ks
where
  go (seen : List String) : List (Option String) → Nat
    | [] => 0
    | none :: ks => go seen ks
    | some k :: ks =>
      if seen.contains k then go seen ks else 5 + k.utf8ByteSize + go (k :: seen) ks

/-- The bytes of the uids `us` in the layout of the arena: a tag, two `u32`
    lengths, the type (`encName`) and the eid. -/
public def uidsBytes (us : List EntityUID) : Nat :=
  us.foldl (fun n u => n + 9 + (encName u.ty).utf8ByteSize + u.eid.utf8ByteSize) 0

end Cedarx.Packed
