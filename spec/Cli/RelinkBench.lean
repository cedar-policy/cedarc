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
  cedarc-relink-bench — time a relink against a compile of the relinked set.
  Internal: `cedarx/scripts/bench_relink.py` runs it.

      cedarc-relink-bench <ms> <input.pb> <art.cepa> <schema.cesc> <links.pb> [--remove <id>]...

  `<input.pb>` is the `ValidationRequest` of the relinked set, `<art.cepa>` the
  compiled policy set to relink, `<schema.cesc>` its compiled schema and `<links.pb>` the
  links to add, as `cedarc relink` takes them. It times `compileRelink` and
  `compilePolicySetEncodedH` of `<input.pb>` (with the SHA-256 of its bytes as input hash),
  each repeated for at least `<ms>` milliseconds, and prints

      relink <ns> compile <ns> equal <true|false>

  with the mean time of one call in nanoseconds. `equal` compares the two
  outputs after copying the input hash (bytes 8 to 40) from the relinked one.
  Exit code 1 if they differ or on an error.
-/
import CedarcSpec.Exec
import CedarProto
import CedarxProto.TInput
import Cli.Sha256

open Cedarx.Packed

/-- Call `f` until `ms` milliseconds have passed; the mean nanoseconds per call. -/
@[noinline] def timeLoop (ms : Nat) (f : Unit → Except String ByteArray) : IO Nat := do
  let start ← IO.monoNanosNow
  let mut calls := 0
  let mut size := 0
  repeat
    match f () with
    | .ok b => size := size + b.size
    | .error _ => size := size + 1
    calls := calls + 1
    if (← IO.monoNanosNow) - start ≥ ms * 1000000 then break
  let stop ← IO.monoNanosNow
  -- `size` is printed by nobody but keeps the calls from being dropped.
  if size = 0 then IO.println "unreachable"
  pure ((stop - start) / calls)

def removes : List String → Option (List String)
  | "--remove" :: id :: rest => (id :: ·) <$> removes rest
  | [] => some []
  | _ => none

def fail (msg : String) : IO UInt32 := do
  IO.eprintln s!"cedarc-relink-bench: {msg}"
  return 1

def main (args : List String) : IO UInt32 := do
  let ms :: inp :: art :: cesc :: lpb :: rest := args
    | fail "usage: cedarc-relink-bench <ms> <input.pb> <art.cepa> <schema.cesc> <links.pb> [--remove <id>]..."
  let some ms := ms.toNat? | fail s!"not a number of milliseconds: {ms}"
  let some rm := removes rest | fail "expected --remove <id> options"
  let ibytes ← IO.FS.readBinFile inp
  let abytes ← IO.FS.readBinFile art
  let compiledSchema ← IO.FS.readBinFile cesc
  let lbytes ← IO.FS.readBinFile lpb
  let .ok (v : Cedarc.ValidationRequestT) := Proto.Message.interpret? ibytes
    | fail s!"cannot parse {inp}"
  let .ok (p : Cedar.Spec.Proto.PolicySet) := Proto.Message.interpret? lbytes
    | fail s!"cannot parse {lpb}"
  let .ok ti := Cedarc.TInput.ofProto v.policies | fail s!"cannot split {inp}"
  let .ok sp := Cedarc.splitPolicySet abytes | fail s!"cannot split {art}"
  let .ok t := Cedarc.Schema.tablesOf v.schema | fail "the schema does not compile (`tablesOf` fails)"
  let md : Wire.Metadata := { hash := Cli.Sha256.hash ibytes, schemaId := Cli.Sha256.hash t }
  let A := p.links.toList.filter fun l => l.id != l.templateId
  let relink := fun (_ : Unit) => Cedarc.compileRelink Cli.Sha256.hash abytes compiledSchema A rm
  let compile := fun (_ : Unit) =>
    Cedarc.compilePolicySetEncodedH ti v.schema sp.kind md Cli.Sha256.hash
  let .ok r := relink () | fail "relink failed"
  let .ok c := compile () | fail "compile failed"
  -- The relink keeps the input hash of `art`; the compile hashes `<input.pb>`.
  let equal := r.size == c.size && r.size ≥ 40 &&
    (c.extract 0 8 ++ r.extract 8 40 ++ c.extract 40 c.size).data == r.data
  let tr ← timeLoop ms relink
  let tc ← timeLoop ms compile
  IO.println s!"relink {tr} compile {tc} equal {equal}"
  return if equal then 0 else 1
