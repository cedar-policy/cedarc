# cedarc

`cedarc` compiles a Cedar policy set and its schema to an artifact (`.cepa`) that `cedarx` and
`cedarz` run, and a schema to a compiled schema (`.cesc`). It is a command-line tool and a Rust
library. `kernel/` holds the compiler passes (the kernel `cedarc-kernel`), which `verif/` proves against the Lean
specification; the rest of the crate reads the input and writes the output
(`../GUARANTEES.md` says what is proved).

Build: `cargo build --release`, which gives `target/release/cedarc`.

## Command line

`cedarc -h`, `--help` and `help` print the usage and exit with 0; `-V` and `--version` print the version.
No argument, or an argument that matches no form, prints the usage on standard error and exits with 1.
Errors are written to standard error as `cedarc: <message>` and exit with 1.

The first three forms are those of the Lean `cedarc` (`../spec/Cli/Cedarc.lean`): same usage line,
messages, exit codes and output bytes, compared by `../cedarx-integration/tests/cli_diff.rs`.

```text
cedarc (--full | --decision) [--payload <string>] <input.pb> <output.cepa>
cedarc --schema <input.pb> <output.cesc>
cedarc --relink [--remove <id>]... <input.cepa> <schema.cesc> <links.pb|links.json> <output.cepa>
```

`<input.pb>` is a protobuf `ValidationRequest` (schema = 1, policies = 2, the encodings of
cedar-policy). `--full` writes an artifact whose program leaves the status of each policy
(`cedarx::kind::FullProgram`), `--decision` one whose program leaves the decision
(`cedarx::kind::DecisionProgram`). `--relink` adds the links of a protobuf `PolicySet` (or of a `links.json`
when the file name ends in `.json`) to an artifact with templates, and removes the links of the `--remove`
ids, without compiling the policies again. A `--remove <id>` may come before, between or after the files.

Two forms read Cedar's own formats and have no Lean counterpart. Their flags come in any order,
each at most once.

```text
cedarc compile (--full | --decision) --policies <file> (--schema <file> | --trusted-cesc <file.cesc>)
               [--payload <string>] [--links <links.json>]
               [--policies-format cedar|json|pb] [--schema-format cedar|json|pb] <output.cepa>
cedarc schema --schema <file> [--schema-format cedar|json|pb] <output.cesc>
```

- The format of a file comes from its extension: policies `.cedar` (Cedar text), `.json` (cedar-policy's
  JSON policy-set format), `.pb` (protobuf `PolicySet`); schema `.cedarschema`, `.json`, `.pb` (protobuf
  `Schema`). `--policies-format` and `--schema-format` override it.
- `--links` is a JSON array in the shape of the template links of the JSON policy-set format
  (`templateId`, `newId`, `values`). It is read only with Cedar text policies; the JSON and protobuf
  policy sets carry their links.
- The input hash in the metadata of the artifact is the SHA-256 of the policies file as given; with
  `--links`, the SHA-256 of `u64 len(policies) ‖ policies ‖ u64 len(links) ‖ links`, lengths little-endian
  (`cedarc::input_hash`). The schema is not hashed; the schema id ties the artifact to its schema.
  Apart from the hash, the artifact is the one the `ValidationRequest` form writes for the same inputs.
- `--trusted-cesc` types the policies with the schema decompiled from the tables of a `.cesc`
  (`cedarc::schema_of_cesc`), and the schema id of the artifact is the one in the header of the
  `.cesc`. The `.cesc` is assumed to come from `cedarc --schema`, that is, to hold the tables of a
  well-formed schema (`FromCompileSchema`, `../spec/CedarcSpec/Exec/Provenance.lean`). `cedarc` does
  not check it: the typing pass uses the tables to omit run-time checks, so other tables can change
  decisions. The one check made is that the id in the header is the SHA-256 of the tables, which
  catches a corrupted file and nothing more. Checking where a `.cesc` comes from, for example with a
  signature, is up to whoever runs `cedarc` or `cedarx`. `--trusted-cesc` excludes `--schema` and
  `--schema-format`. The forms with `--schema <file>` do not rely on this assumption.

Before an artifact is written, `cedarc::check_limits` decodes it with the kernel's decoder and
applies the checks of `cedarx`'s loader (UTF-8 of the strings, the kind). A failure is reported as
`the artifact exceeds the limits`, as the Lean tool reports it.

## Library

```rust
let (schema, _) = cedar_policy::Schema::from_cedarschema_str(&schema_text)?;
let policies: cedar_policy::PolicySet = policy_text.parse()?;
let hash: [u8; 32] = cedarc::input_hash(&policy_bytes, None).try_into().unwrap(); // the caller hashes its input
let artifact: Vec<u8> = cedarc::compile(&policies, &schema, cedarc::Kind::Decision, hash)?;
let cesc: Vec<u8> = cedarc::compile_schema_from(&schema)?;
```

- `compile(&PolicySet, &Schema, Kind, [u8; 32])` gives the artifact of the policy set, with no payload. The
  caller provides the 32-byte hash of its input, which the artifact has as input hash. For the bytes of
  `cedarc compile --policies <p.pb> --schema <s>`, pass `cedarc::input_hash(&contents_of_p_pb, None)`, a `Vec<u8>` of 32 bytes, converted with `try_into()`.
- `compile_schema_from(&Schema)` gives the bytes of `cedarc schema`.
- `Format` (`Cedar`, `Json`, `Protobuf`; `FromStr` and `as_str` use the names `cedar`, `json`, `pb`), `parse_policies`
  and `parse_schema` read the formats of the command line.
- `from_ast`, `from_pb`, `compile_artifact`, `compile_schema`, `relink` and `check_limits` are the
  steps `compile` is made of. All return `CompileError`, an enum of `Input`, `Schema`, `Compile`,
  `Limits` and `Relink` whose `Display` is the message the command line prints; `RelinkError`
  has `Debug`, `Display` and `Error` too.

The library and its tests depend on `cedarx-kernel` and not on `cedarx`. The tests that need both
`cedarc` and `cedarx` (the differential tests against Lean and the command line on the benchmark
cases, which use the fixtures of `cedarx-integration`) are in `../cedarx-integration`.

## Tests

`cargo test --release` runs `tests/dump.rs` (against `cedarc-dump`, built in `../spec`; its header says
how to point at it) and `tests/input.rs`, which needs no Lean executable, and the tests of the kernel
(`kernel/tests`). The differential tests against the Lean executables on the cases of `../docs/DESIGN.md`
§6 (`$CEDAR_EXAMPLES`, `$CEDAR_BENCHMARKING_CORPUS`), and the tests of the command line, use the fixtures
of `cedarx` and are in `../cedarx-integration`: `cargo test --release` there (each test file says which Lean
executable it needs, and its header says how to point at it).
