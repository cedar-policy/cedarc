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
  cedarc — compile a Cedar policy set for the Rust packed VM.

      cedarc --full [--payload <string>] <input.pb> <output.cepa>
      cedarc --decision [--payload <string>] <input.pb> <output.cepa>
      cedarc --schema <input.pb> <output.cesc>
      cedarc --relink [--remove <id>]... <input.cepa> <schema.cesc> <links.pb> <output.cepa>

  The input is a protobuf `ValidationRequest` (`cedar-lean-ffi/protobuf_schema/
  Messages.proto`: schema = 1, policies = 2), the message cedar-spec's FFI uses
  for validation; cedar-policy's `protobufs` feature encodes both fields. The
  policies are read as Cedar's protobuf `PolicySet` (`ValidationRequestT`,
  `CedarxProto/TInput.lean`) and split into static policies, templates and
  links (`TInput.ofProto`): a link whose id is its template's id is a static
  policy. The
  output is the artifact described in `CedarxSpec/Exec/Wire.lean`, with the
  full program (`--full`) or the decision program (`--decision`), compiled by
  `compileArtifactH`. With templates, it has the link types section (section 2)
  and the links section, whose links digest is the SHA-256 of
  `Wire.linksDigestInput` of the rows. A template
  without a valid link and an invalid link are compile errors. Its
  metadata holds the SHA-256 hash of the bytes of `<input.pb>`, the payload
  string (empty without `--payload`), which the runtime returns unchanged, and
  the schema id, the SHA-256 hash of the tables of the compiled schema, which
  `--schema` writes in the compiled schema's header. With
  `--schema`, the policies are ignored and the output is the compiled schema of
  `CedarcSpec/Exec/SchemaCheck.lean` (`compileSchemaArtifact`). An artifact
  beyond the limits of every runtime (`CedarxSpec/Exec/Limits.lean`) is not
  written: `cedarc` decodes it (`Cli/Decode.lean`) first. Exit code 0 on success,
  1 on a usage, parse or compile error or an artifact beyond the limits
  (message on stderr).

  With `--relink`, the input is an artifact with templates that `cedarc` wrote,
  and the output is that artifact with the links of the `--remove` ids removed
  and the links of `<links.pb>` added after the others (`compileRelink`,
  `CedarcSpec/Exec/Relink.lean`). `<schema.cesc>` is the compiled schema of the
  schema the artifact was compiled for; its schema id must be the artifact's.
  `<links.pb>` is Cedar's protobuf `PolicySet`: its links are added in message
  order, its templates are ignored (a link names a template of the artifact by
  id), and a static policy in it is an error. The kind, the input hash, the
  schema id, the payload and the programs are those of the input artifact.
-/
import CedarcSpec.Exec
import CedarProto
import CedarxProto.TInput
import Cli.Sha256
import Cli.Decode

open Cedarx

open Cedar.Validation
open Cedarx.Packed

def usage : String :=
  "usage: cedarc (--full | --decision) [--payload <string>] <input.pb> <output.cepa> | cedarc --schema <input.pb> <output.cesc> | cedarc --relink [--remove <id>]... <input.cepa> <schema.cesc> <links.pb> <output.cepa>"

/-- The `--remove` ids and the other arguments, each in order: a `--remove <id>` may be
anywhere. -/
def removes : List String → List String × List String
  | "--remove" :: id :: rest => let (rs, args) := removes rest; (id :: rs, args)
  | a :: rest => let (rs, args) := removes rest; (rs, a :: args)
  | [] => ([], [])

def relink (args : List String) : IO UInt32 := do
  let (rm, files) := removes args
  let [inp, cesc, lpb, out] := files | IO.eprintln usage; return 1
  if files.any (·.startsWith "--") then IO.eprintln usage; return 1
  let art ← IO.FS.readBinFile inp
  let compiledSchema ← IO.FS.readBinFile cesc
  let lbytes ← IO.FS.readBinFile lpb
  match (Proto.Message.interpret? lbytes : Except String Cedar.Spec.Proto.PolicySet) with
  | .error e =>
    IO.eprintln s!"cedarc: cannot parse {lpb}: {e}"
    return 1
  | .ok p =>
    if let some l := p.links.toList.find? (fun l => l.id == l.templateId) then
      IO.eprintln s!"cedarc: {lpb}: {l.id} is a static policy"
      return 1
    let A := p.links.toList.filter fun l => l.id != l.templateId
    match Cedarc.compileRelink Cli.Sha256.hash art compiledSchema A rm with
    | .error e =>
      IO.eprintln s!"cedarc: {e}"
      return 1
    | .ok b =>
      if let .error e := Cli.Decode.decodeArtifact b then
        IO.eprintln s!"cedarc: the artifact exceeds the limits: {e}"
        return 1
      IO.FS.writeBinFile out b
      return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | "--relink" :: rest => relink rest
  | ["--schema", inp, out] =>
    let bytes ← IO.FS.readBinFile inp
    match (Proto.Message.interpret? bytes : Except String Proto.ValidationRequest) with
    | .error e =>
      IO.eprintln s!"cedarc: cannot parse {inp}: {e}"
      return 1
    | .ok v =>
      match Cedarc.Schema.tablesOf v.schema >>= fun t =>
          Cedarc.Schema.compileSchemaArtifact (Cli.Sha256.hash t) v.schema with
      | .error e =>
        IO.eprintln s!"cedarc: {e}"
        return 1
      | .ok b =>
        IO.FS.writeBinFile out b
        return 0
  | flag :: rest =>
    let some (payload, inp, out) := (match rest with
        | ["--payload", p, inp, out] => some (p, inp, out)
        | [inp, out] => some ("", inp, out)
        | _ => none)
      | IO.eprintln usage; return 1
    let some kind := (match flag with
        | "--full" => some Kind.full | "--decision" => some Kind.decision | _ => none)
      | IO.eprintln usage; return 1
    let bytes ← IO.FS.readBinFile inp
    match (Proto.Message.interpret? bytes : Except String Cedarc.ValidationRequestT) with
    | .error e =>
      IO.eprintln s!"cedarc: cannot parse {inp}: {e}"
      return 1
    | .ok v =>
      -- The schema id: what `--schema` writes in the header of the compiled
      -- schema; zeros (the default) for a schema `tablesOf` does not support.
      let md : Wire.Metadata := match Cedarc.Schema.tablesOf v.schema with
        | .ok t => { hash := Cli.Sha256.hash bytes, schemaId := Cli.Sha256.hash t, payload }
        | .error _ => { hash := Cli.Sha256.hash bytes, payload }
      match Cedarc.TInput.ofProto v.policies >>= fun ti =>
          Cedarc.compileArtifactH ti v.schema kind md Cli.Sha256.hash with
      | .error e =>
        IO.eprintln s!"cedarc: {e}"
        return 1
      | .ok b =>
        if let .error e := Cli.Decode.decodeArtifact b then
          IO.eprintln s!"cedarc: the artifact exceeds the limits: {e}"
          return 1
        IO.FS.writeBinFile out b
        return 0
  | [] =>
    IO.eprintln usage
    return 1
