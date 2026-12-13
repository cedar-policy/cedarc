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
  cedarx-schema-check — check the compiled schema
  (`CedarcSpec/Exec/SchemaCheck.lean`) against Cedar's validation of requests
  and entities.

      cedarx-schema-check <input.pb> <request.pb>...

  `input.pb` is a protobuf `ValidationRequest` (its schema is used), each
  `request.pb` an `AuthorizationRequest`, as `cedarx/examples/bench.rs` and
  `cedarx/examples/invalid_probe.rs` write them. For each request file it
  compares `checkRequest` with `validateRequest`, and `checkEntities` with
  `entitiesMatchEnvironment` (the environments of a schema all have its
  entity and action types). Prints one line per mismatch and a summary
  (`summary <files> <requests accepted> <entities accepted> <mismatches>`);
  exits with 1 on a mismatch.
-/
import CedarcSpec.Exec.SchemaCheck
import CedarProto

open Cedar.Spec Cedar.Validation

def main (args : List String) : IO UInt32 := do
  match args with
  | inp :: reqs =>
    let bytes ← IO.FS.readBinFile inp
    let v ← match (Proto.Message.interpret? bytes : Except String Proto.ValidationRequest) with
      | .ok v => pure v
      | .error e => IO.eprintln s!"cedarx-schema-check: {inp}: {e}"; return 1
    let cs ← match Cedarc.Schema.compileSchema v.schema with
      | .ok cs => pure cs
      | .error e => IO.eprintln s!"cedarx-schema-check: {e}"; return 1
    let env : TypeEnv := { ets := v.schema.ets, acts := v.schema.acts, reqty := default }
    let mut bad := 0
    let mut reqOk := 0
    let mut entOk := 0
    for r in reqs do
      let b ← IO.FS.readBinFile r
      let ar ← match (Proto.Message.interpret? b : Except String AuthorizationRequest) with
        | .ok ar => pure ar
        | .error e => IO.eprintln s!"cedarx-schema-check: {r}: {e}"; return 1
      let cr := Cedarc.Schema.checkRequest cs ar.request
      let sr := (validateRequest v.schema ar.request).isOk
      let ce := Cedarc.Schema.checkEntities cs ar.entities
      let se := (entitiesMatchEnvironment env ar.entities).isOk
      if cr then reqOk := reqOk + 1
      if ce then entOk := entOk + 1
      if cr != sr || ce != se then
        bad := bad + 1
        IO.println s!"MISMATCH {r}: request checker {cr} spec {sr}; entities checker {ce} spec {se}"
    IO.println s!"summary {reqs.length} {reqOk} {entOk} {bad}"
    return (if bad == 0 then 0 else 1)
  | _ =>
    IO.eprintln "usage: cedarx-schema-check <input.pb> <request.pb>..."
    return 1
