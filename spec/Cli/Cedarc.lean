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

      cedarc --schema <file> --policies <file> [--out-schema <file.cesc>]
             [--full | --decision] [--payload <string>] <output.cepa>
      cedarc --trusted-cesc <file.cesc> --policies <file> [--full | --decision]
             [--payload <string>] <output.cepa>
      cedarc --schema <file> <output.cesc>
      cedarc relink [--remove <id>]... <input.cepa> <schema.cesc> <links.pb> <output.cepa>

  This tool has the grammar, the usage text, the messages and the exit codes of
  the Rust `cedarc` (`cedarc/src/main.rs`, `cedarc/README.md`), and reads only
  the `pb` format: the schema is Cedar's protobuf `Schema`, the policies and the
  links are Cedar's protobuf `PolicySet`. A file in another format, by its
  extension or by `--schema-format` or `--policies-format`, is an error, and so
  is `--links`, which is read only with Cedar text policies.

  The policies are split into static policies, templates and links
  (`TInput.ofProto`, `CedarxProto/TInput.lean`): a link whose id is its
  template's id is a static policy. The output is the compiled policy set described in
  `CedarxSpec/Exec/Wire.lean`, with the full program (the default, or `--full`)
  or the decision program (`--decision`), compiled by `compilePolicySetEncodedH`. With
  templates, it has the link types section (section 2) and the links section,
  whose links digest is the SHA-256 of `Wire.linksDigestInput` of the rows. A
  template without a valid link and an invalid link are compile errors. Its
  metadata holds the SHA-256 hash of the bytes of the policies file, the payload
  string (empty without `--payload`), which the runtime returns unchanged, and
  the schema id, the SHA-256 hash of the tables of the compiled schema
  (`tablesOf`), which is also written in the header of the compiled schema.
  `--out-schema` also writes the compiled schema of `CedarcSpec/Exec/SchemaCheck.lean`
  (`compileSchemaEncoded`); without `--policies`, the compiled schema is the
  only output. A compiled policy set beyond the limits of every runtime
  (`CedarxSpec/Exec/Limits.lean`) is not written: `cedarc` decodes it
  (`Cli/Decode.lean`) first. Exit code 0 on success, 1 on a usage, parse or
  compile error or a compiled policy set beyond the limits (message on stderr).

  With `--trusted-cesc`, the schema is the one decompiled from the tables of the
  `.cesc` (`decompileSchema`, `CedarcSpec/Exec/SchemaDecompile.lean`), and the
  schema id is the one in its header. The `.cesc` is assumed to come from
  `cedarc` (`FromCompileSchema`, `CedarcSpec/Exec/Provenance.lean`); the one
  check made is that the id is the SHA-256 of the tables (`IdIsTablesHash`).

  With `relink`, the input is a compiled policy set with templates that `cedarc` wrote,
  and the output is that compiled policy set with the links of the `--remove` ids removed
  and the links of `<links.pb>` added after the others (`compileRelink`,
  `CedarcSpec/Exec/Relink.lean`). `<schema.cesc>` is the compiled schema of the
  schema the compiled policy set was compiled for; its schema id must be that of the compiled policy set.
  `<links.pb>` is Cedar's protobuf `PolicySet`: its links are added in message
  order, its templates are ignored (a link names a template of the compiled policy set by
  id), and a static policy in it is an error. The kind, the input hash, the
  schema id, the payload and the programs are those of the input compiled policy set.
-/
import CedarcSpec.Exec
import CedarProto
import CedarxProto.TInput
import Cli.Sha256
import Cli.Decode

open Cedarx

open Cedar.Validation
open Cedarx.Packed

/-- The usage text, equal to `USAGE` in `cedarc/src/main.rs`. -/
def usage : String := String.intercalate "\n" [
  "usage: cedarc --schema <file> --policies <file> [--out-schema <file.cesc>] [--full | --decision] [--payload <string>] [--links <links.json>] [--schema-format cedar|json|pb] [--policies-format cedar|json|pb] <output.cepa>",
  "       cedarc --trusted-cesc <file.cesc> --policies <file> [--full | --decision] [--payload <string>] [--links <links.json>] [--policies-format cedar|json|pb] <output.cepa>",
  "       cedarc --schema <file> [--schema-format cedar|json|pb] <output.cesc>",
  "       cedarc relink [--remove <id>]... <input.cepa> <schema.cesc> <links.pb|links.json> <output.cepa>",
  "       cedarc -h | --help | -V | --version",
  "The format of a file is taken from its extension (.cedar or .cedarschema, .json, .pb), unless --schema-format or --policies-format gives it. --trusted-cesc takes a .cesc written by cedarc and does not check where it comes from (see cedarc/README.md). The schema must have a request environment: an action that applies to a principal type and a resource type."]

/-- The computations of the command line: an error is a message, printed after
    `cedarc: `, or `usage`, printed alone. -/
abbrev M := ExceptT String IO

def liftE {α : Type} (x : Except String α) : M α := ExceptT.mk (pure x)

def H : ByteArray → ByteArray := Cli.Sha256.hash

/-! ### Formats -/

inductive Format where
  | cedar | json | pb
deriving BEq

def Format.name : Format → String
  | .cedar => "cedar" | .json => "json" | .pb => "pb"

/-- The format of `path`: `over` if given, else the format of the extension,
    `cedarExt` (Cedar text), `json` or `pb`. `flag` is the option that
    overrides it, for the message. -/
def formatOf (path : String) (over : Option String) (cedarExt flag : String) :
    Except String Format :=
  match over with
  | some "cedar" => .ok .cedar
  | some "json" => .ok .json
  | some "pb" => .ok .pb
  | some f => .error s!"unknown format {f} for {flag} (cedar, json or pb)"
  | none =>
    let unknown : Except String Format := .error
      s!"cannot tell the format of {path} from its extension (.{cedarExt}, .json or .pb): use {flag}"
    match (System.FilePath.mk path).extension with
    | some "json" => .ok .json
    | some "pb" => .ok .pb
    | some e => if e == cedarExt then .ok .cedar else unknown
    | none => unknown

/-- Fails unless `fmt` is `pb`, the only format this tool reads. -/
def pbOnly (path : String) (fmt : Format) : Except String Unit :=
  if fmt == .pb then .ok ()
  else .error s!"the Lean cedarc reads only the pb format, and {path} is in the {fmt.name} format"

/-! ### Options -/

/-- The options of the compile forms, and the output file. -/
structure Flags where
  full : Bool := false
  decision : Bool := false
  payload : Option String := none
  policies : Option String := none
  schema : Option String := none
  trustedCesc : Option String := none
  outSchema : Option String := none
  links : Option String := none
  policiesFormat : Option String := none
  schemaFormat : Option String := none
  out : Option String := none

/-- `some (some v)` if the option is not set yet, `none` if it is. -/
def setOnce (cur : Option String) (v : String) : Option (Option String) :=
  if cur.isSome then none else some (some v)

/-- The options of `args`, in any order, each at most once, and at most one
    output file; `none` on anything else. -/
def parseFlags : List String → Flags → Option Flags
  | [], f => some f
  | "--full" :: rest, f => if f.full then none else parseFlags rest { f with full := true }
  | "--decision" :: rest, f =>
    if f.decision then none else parseFlags rest { f with decision := true }
  | "--payload" :: v :: rest, f => do
    parseFlags rest { f with payload := ← setOnce f.payload v }
  | "--policies" :: v :: rest, f => do
    parseFlags rest { f with policies := ← setOnce f.policies v }
  | "--schema" :: v :: rest, f => do
    parseFlags rest { f with schema := ← setOnce f.schema v }
  | "--trusted-cesc" :: v :: rest, f => do
    parseFlags rest { f with trustedCesc := ← setOnce f.trustedCesc v }
  | "--out-schema" :: v :: rest, f => do
    parseFlags rest { f with outSchema := ← setOnce f.outSchema v }
  | "--links" :: v :: rest, f => do
    parseFlags rest { f with links := ← setOnce f.links v }
  | "--policies-format" :: v :: rest, f => do
    parseFlags rest { f with policiesFormat := ← setOnce f.policiesFormat v }
  | "--schema-format" :: v :: rest, f => do
    parseFlags rest { f with schemaFormat := ← setOnce f.schemaFormat v }
  | a :: rest, f =>
    if a.startsWith "--" then none
    else do parseFlags rest { f with out := ← setOnce f.out a }

/-! ### Inputs -/

/-- The schema of `--schema <path>`, a protobuf `Schema`. -/
def readSchema (path : String) (over : Option String) : M Cedar.Validation.Schema := do
  let fmt ← liftE (formatOf path over "cedarschema" "--schema-format")
  liftE (pbOnly path fmt)
  let b ← IO.FS.readBinFile path
  match (Proto.Message.interpret? b : Except String Cedar.Validation.Proto.Schema) >>=
      Cedar.Validation.Proto.Schema.toSchema with
  | .ok s => pure s
  | .error e => throw s!"cannot parse {path}: {e}"

/-- Is a type of `nodes` nested deeper than `maxDepth`, the bound of the schema
    compiler? The same check as `too_deep` in `cedarc/src/lib.rs`, which guards
    the recursion of the Rust decompiler. A child at an index that is not below
    its parent is skipped here; `decompileSchema` rejects it. -/
def tooDeep (nodes : Array Cedarc.Schema.Node) : Bool := Id.run do
  let mut depth : Array Nat := #[]
  for i in [0:nodes.size] do
    let below := fun j => if j < i then depth[j]! else 0
    let d := 1 + match nodes[i]! with
      | .set j => below j
      | .record fs => fs.foldl (fun m (_, _, j) => max m (below j)) 0
      | _ => 0
    if d > Cedarc.Schema.maxDepth then return true
    depth := depth.push d
  return false

/-- The schema decompiled from the `.cesc` `b`, and its schema id
    (`schema_of_cesc` in `cedarc/src/lib.rs`). -/
def schemaOfCesc (b : ByteArray) : Except String (Cedar.Validation.Schema × ByteArray) := do
  let (id, cs) ← (Cedarc.Schema.decodeSchema b).mapError (s!"compiled schema: {·}")
  let t ← Cedarc.Schema.encodeTables .empty cs
  unless (H t).data == id.data do
    throw "compiled schema: the schema id is not the SHA-256 of the tables"
  if tooDeep cs.nodes then throw "compiled schema: type nested too deeply"
  let s ← Cedarc.Schema.decompileSchema cs
  pure (s, id)

/-- The compiled schema of `s`, with the SHA-256 of its tables as schema id. -/
def compileSchemaBytes (s : Cedar.Validation.Schema) : Except String ByteArray :=
  Cedarc.Schema.tablesOf s >>= fun t => Cedarc.Schema.compileSchemaEncoded (H t) s

/-! ### Modes -/

/-- The `--remove` ids and the other arguments, each in order: a `--remove <id>` may be
anywhere. -/
def removes : List String → List String × List String
  | "--remove" :: id :: rest => let (rs, args) := removes rest; (id :: rs, args)
  | a :: rest => let (rs, args) := removes rest; (rs, a :: args)
  | [] => ([], [])

/-- `cedarc relink`, on the arguments after `relink`. -/
def relink (args : List String) : M Unit := do
  let (rm, files) := removes args
  let [inp, cesc, lpb, out] := files | throw usage
  if files.any (·.startsWith "--") then throw usage
  let art ← IO.FS.readBinFile inp
  let compiledSchema ← IO.FS.readBinFile cesc
  let lbytes ← IO.FS.readBinFile lpb
  if lpb.endsWith ".json" then liftE (pbOnly lpb .json)
  match (Proto.Message.interpret? lbytes : Except String Cedar.Spec.Proto.PolicySet) with
  | .error e => throw s!"cannot parse {lpb}: {e}"
  | .ok p =>
    if let some l := p.links.toList.find? (fun l => l.id == l.templateId) then
      throw s!"{lpb}: {l.id} is a static policy"
    let A := p.links.toList.filter fun l => l.id != l.templateId
    let b ← liftE (Cedarc.compileRelink H art compiledSchema A rm)
    if let .error e := Cli.Decode.decodeArtifact b then
      throw s!"the compiled policy set exceeds the limits: {e}"
    IO.FS.writeBinFile out b

/-- `cedarc --schema <file> <output.cesc>`: the schema alone. The output is the
    output file or `--out-schema`, exactly one of them. -/
def schemaOnly (f : Flags) : M Unit := do
  let out ← match f.out, f.outSchema with
    | some o, none => pure o
    | none, some o => pure o
    | none, none => throw "missing the output file"
    | some _, some _ => throw usage
  let some sp := f.schema | throw usage
  let s ← readSchema sp f.schemaFormat
  let b ← liftE (compileSchemaBytes s)
  IO.FS.writeBinFile out b

/-- `cedarc --policies <file> (--schema <file> | --trusted-cesc <file.cesc>) ...
    <output.cepa>`: the policy set, and with `--out-schema` the schema too. Both
    files are written only if both compilations succeed. -/
def compile (f : Flags) (pp : String) : M Unit := do
  let kind ← match f.full, f.decision with
    | _, false => pure Kind.full
    | false, true => pure Kind.decision
    | true, true => throw "--full and --decision are exclusive"
  match f.schema, f.trustedCesc with
  | some _, some _ => throw "--schema and --trusted-cesc are exclusive"
  | none, none => throw "missing --schema <file> or --trusted-cesc <file.cesc>"
  | none, some _ =>
    if f.schemaFormat.isSome then throw "--schema-format does not apply to --trusted-cesc"
    if f.outSchema.isSome then throw "--out-schema needs --schema <file>"
  | some _, none => pure ()
  let some out := f.out | throw "missing the output file"
  let (schema, trustedId) ← match f.schema, f.trustedCesc with
    | some sp, _ => do pure ((← readSchema sp f.schemaFormat), none)
    | none, some cp => do
      let b ← IO.FS.readBinFile cp
      match schemaOfCesc b with
      | .ok (s, id) => pure (s, some id)
      | .error e => throw s!"{cp}: {e}"
    | none, none => throw usage
  let pfmt ← liftE (formatOf pp f.policiesFormat "cedar" "--policies-format")
  liftE (pbOnly pp pfmt)
  if f.links.isSome then
    throw s!"--links is only read with Cedar text policies; a {pfmt.name} policy set carries its links"
  let pbytes ← IO.FS.readBinFile pp
  let p ← match (Proto.Message.interpret? pbytes : Except String Cedar.Spec.Proto.PolicySet) with
    | .ok p => pure p
    | .error e => throw s!"cannot parse {pp}: {e}"
  -- The schema id: the one in the header of the `.cesc`, or the SHA-256 of the
  -- tables of the schema; zeros (the default) for a schema `tablesOf` does not
  -- support.
  let md0 : Wire.Metadata := { hash := H pbytes, payload := f.payload.getD "" }
  let md : Wire.Metadata := match trustedId with
    | some id => { md0 with schemaId := id }
    | none => match Cedarc.Schema.tablesOf schema with
      | .ok t => { md0 with schemaId := H t }
      | .error _ => md0
  let b ← liftE (Cedarc.TInput.ofProto p >>= fun ti => Cedarc.compilePolicySetEncodedH ti schema kind md H)
  if let .error e := Cli.Decode.decodeArtifact b then
    throw s!"the compiled policy set exceeds the limits: {e}"
  let cesc ← match f.outSchema with
    | some o => do pure (some (o, ← liftE (compileSchemaBytes schema)))
    | none => pure none
  IO.FS.writeBinFile out b
  if let some (o, c) := cesc then IO.FS.writeBinFile o c

/-- `cedarc` on `args`, the arguments after the program name. Without
    `--policies`, the schema alone is compiled. -/
def run (args : List String) : M Unit := do
  match args with
  | [] => throw usage
  | "relink" :: rest => relink rest
  | _ =>
    let some f := parseFlags args {} | throw usage
    if let some pp := f.policies then
      compile f pp
    else
      let needsPolicies := [("--full", f.full), ("--decision", f.decision),
        ("--payload", f.payload.isSome), ("--links", f.links.isSome),
        ("--policies-format", f.policiesFormat.isSome), ("--trusted-cesc", f.trustedCesc.isSome)]
      if let some (flag, _) := needsPolicies.find? (·.2) then
        throw s!"{flag} needs --policies <file>"
      if f.schema.isNone then throw usage
      schemaOnly f

def main (args : List String) : IO UInt32 := do
  if args == ["-h"] || args == ["--help"] || args == ["help"] then
    IO.println usage
    return 0
  if args == ["-V"] || args == ["--version"] then
    IO.println "cedarc (Lean specification)"
    return 0
  match ← (run args).run with
  | .ok () => return 0
  | .error e =>
    if e == usage then IO.eprintln usage else IO.eprintln s!"cedarc: {e}"
    return 1
