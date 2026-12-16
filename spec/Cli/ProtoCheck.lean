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
  cedarx-proto-check — check `Cedarx.Proto.entities` (`CedarxProto/Entities.lean`)
  against cedar-spec's `CedarProto` decoder of entities, on files of protobuf
  `Entities` messages, and `Cedarx.Proto.request` (`CedarxProto/Request.lean`) against
  `CedarProto`'s decoder of requests, on files of protobuf `Request` messages.

      cedarx-proto-check [--request] [--dump DIR] <file.pb>...

  For each file, both decoders must fail, or both succeed with the same entities (the same
  request with `--request`). Prints one line per mismatch and a summary; exits with 1 on a
  mismatch.

  With `--dump DIR`, writes the entities `Cedarx.Proto.entities` returns for
  `F.pb`, when it succeeds, to `DIR/F.dump`, so that a Rust test can compare
  the store the Rust loader builds from `F.pb` with the store built from them.
  The dump is JSON with no Cedar syntax in it, in the order of the spec's maps
  and sets (sorted): an array of `{"uid", "attrs", "parents", "tags"}`, a UID
  is `[path, basename, eid]`, a record is an array of `[key, value]`, and a
  value is an object with one key: `bool`, `long`, `string`, `uid`, `set`,
  `record`, `decimal` (1/10000), `datetime` and `duration` (milliseconds), or
  `ip` (`[v6, address as a decimal string, prefix length]`). `parents` is the
  spec's ancestor set. With `--request`, the dump is `{"principal", "action", "resource",
  "context"}`, the context being a record.
-/
import CedarProto
import CedarxProto

open Proto

/-- `CedarProto`'s decoding of an `Entities` message. -/
def cedarProtoEntities (b : ByteArray) : Except String Cedar.Spec.Entities :=
  (Message.interpret? b : Except String Cedar.Spec.Proto.Entities).map
    Cedar.Spec.Proto.Entities.toEntities

open Cedar.Spec in
def uidDump (u : EntityUID) : Lean.Json :=
  .arr #[.arr (u.ty.path.map Lean.Json.str).toArray, .str u.ty.id, .str u.eid]

def tagged (k : String) (v : Lean.Json) : Lean.Json := .mkObj [(k, v)]

def int (i : Int) : Lean.Json := .num (Lean.JsonNumber.fromInt i)

open Cedar.Spec Cedar.Spec.Ext.IPAddr in
def ipDump : IPNet → Lean.Json
  | .V4 c => .arr #[.bool false, .str (toString c.addr.toNat), int c.pre.toNat]
  | .V6 c => .arr #[.bool true, .str (toString c.addr.toNat), int c.pre.toNat]

open Cedar.Spec in
def valueDump : Value → Lean.Json
  | .prim (.bool b) => tagged "bool" (.bool b)
  | .prim (.int i) => tagged "long" (int i.toInt)
  | .prim (.string s) => tagged "string" (.str s)
  | .prim (.entityUID u) => tagged "uid" (uidDump u)
  | .ext (.decimal d) => tagged "decimal" (int d.toInt)
  | .ext (.ipaddr ip) => tagged "ip" (ipDump ip)
  | .ext (.datetime d) => tagged "datetime" (int d.val.toInt)
  | .ext (.duration d) => tagged "duration" (int d.val.toInt)
  | .set (.mk vs) => tagged "set" (.arr (vs.attach.map fun ⟨v, _⟩ => valueDump v).toArray)
  | .record (.mk kvs) => tagged "record"
      (.arr (kvs.attach.map fun ⟨(k, v), _⟩ => .arr #[.str k, valueDump v]).toArray)
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  · have := List.sizeOf_lt_of_mem ‹_ ∈ vs›
    omega
  · have := List.sizeOf_lt_of_mem ‹_ ∈ kvs›
    simp only [Prod.mk.sizeOf_spec] at this; omega

open Cedar.Spec in
def recordDump (m : Cedar.Data.Map String Value) : Lean.Json :=
  .arr (m.toList.map fun (k, v) => .arr #[.str k, valueDump v]).toArray

open Cedar.Spec in
def entitiesDump (es : Entities) : Lean.Json :=
  .arr (es.toList.map fun (u, d) => Lean.Json.mkObj [
    ("uid", uidDump u),
    ("attrs", recordDump d.attrs),
    ("parents", .arr (d.ancestors.toList.map uidDump).toArray),
    ("tags", recordDump d.tags)]).toArray

/-- `CedarProto`'s decoding of a `Request` message. -/
def cedarProtoRequest (b : ByteArray) : Except String Cedar.Spec.Request :=
  (Message.interpret? b : Except String Cedar.Spec.Proto.Request) >>=
    Cedar.Spec.Proto.Request.toRequest

open Cedar.Spec in
def requestDump (r : Request) : Lean.Json :=
  Lean.Json.mkObj [("principal", uidDump r.principal), ("action", uidDump r.action),
    ("resource", uidDump r.resource), ("context", recordDump r.context)]

def checkRequests (out : Option String) (files : List String) : IO UInt32 := do
  let mut bad := 0
  let mut oks := 0
  for f in files do
    let b ← IO.FS.readBinFile f
    match cedarProtoRequest b, Cedarx.Proto.request b with
    | .ok r₁, .ok r₂ =>
      if let some d := out then
        let stem := (System.FilePath.mk f).fileStem.getD f
        IO.FS.writeFile (System.FilePath.mk d / s!"{stem}.dump") (requestDump r₂).compress
      if r₁ == r₂ then oks := oks + 1
      else
        IO.println s!"{f}: the decoders return different requests"
        bad := bad + 1
    | .error _, .error _ => pure ()
    | .ok _, .error e =>
      IO.println s!"{f}: CedarProto decodes it, Cedarx.Proto fails: {e}"
      bad := bad + 1
    | .error e, .ok _ =>
      IO.println s!"{f}: Cedarx.Proto decodes it, CedarProto fails: {e}"
      bad := bad + 1
  IO.println s!"{files.length} files, {oks} decoded alike, {bad} mismatches"
  return if bad == 0 then 0 else 1

def main (args : List String) : IO UInt32 := do
  let (isRequest, args) := match args with
    | "--request" :: fs => (true, fs)
    | fs => (false, fs)
  let (out, files) := match args with
    | "--dump" :: d :: fs => (some d, fs)
    | fs => (none, fs)
  if isRequest then return ← checkRequests out files
  let mut bad := 0
  let mut oks := 0
  for f in files do
    let b ← IO.FS.readBinFile f
    match cedarProtoEntities b, Cedarx.Proto.entities b with
    | .ok e₁, .ok e₂ =>
      if let some d := out then
        let stem := (System.FilePath.mk f).fileStem.getD f
        IO.FS.writeFile (System.FilePath.mk d / s!"{stem}.dump") (entitiesDump e₂).compress
      if e₁ == e₂ then oks := oks + 1
      else
        IO.println s!"{f}: the decoders return different entities"
        bad := bad + 1
    | .error _, .error _ => pure ()
    | .ok _, .error e =>
      IO.println s!"{f}: CedarProto decodes it, Cedarx.Proto fails: {e}"
      bad := bad + 1
    | .error e, .ok _ =>
      IO.println s!"{f}: Cedarx.Proto decodes it, CedarProto fails: {e}"
      bad := bad + 1
  IO.println s!"{files.length} files, {oks} decoded alike, {bad} mismatches"
  return if bad == 0 then 0 else 1
