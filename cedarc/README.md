# cedarc

`cedarc` compiles a Cedar policy set and its schema to a compiled policy set (`.cepa`) that `cedarx` and
`cedarz` run, and a schema to a compiled schema (`.cesc`). In this documentation, the *compiled policy set* is
the `.cepa` file, and the *compiled schema* is the `.cesc` file.

`cedarc` is a command-line tool and a Rust library. The compiler passes are in the kernel crate
`cedarc-kernel` (`kernel/`), which is proved against the Lean specification in `verif/`. The rest of
the crate reads the input, hashes it and writes the output. The guarantees and their gaps are listed
in `../GUARANTEES.md`.

Build: `cargo build --release`, which gives `target/release/cedarc`.

## Command line

```text
cedarc --schema <file> --policies <file> [--out-schema <file.cesc>] [--full | --decision]
       [--payload <string>] [--links <links.json>]
       [--schema-format cedar|json|pb] [--policies-format cedar|json|pb] <output.cepa>
cedarc --trusted-cesc <file.cesc> --policies <file> [--full | --decision]
       [--payload <string>] [--links <links.json>] [--policies-format cedar|json|pb] <output.cepa>
cedarc --schema <file> [--schema-format cedar|json|pb] <output.cesc>
cedarc relink [--remove <id>]... <input.cepa> <schema.cesc> <links.pb|links.json> <output.cepa>
cedarc -h | --help | -V | --version
```

For example, from the directory `demo/example`:

```console
$ cedarc --schema schema.cedarschema --policies policy.cedar --out-schema schema.cesc full.cepa
```

compiles the policy set to `full.cepa` and the schema to `schema.cesc`.

With `--policies`, `cedarc` compiles the policy set to a compiled policy set, for the schema of `--schema` or
of `--trusted-cesc`. The program of the compiled policy set is the full program
(`cedarx::kind::FullProgram`), which leaves the status of each policy; with `--decision` it is the
decision program (`cedarx::kind::DecisionProgram`), which leaves the decision. `--full` selects the
default. `--out-schema` also writes the compiled schema of `--schema`; the schema id in the
metadata of the compiled policy set is the id in the header of that compiled schema. Without `--policies`,
`cedarc` compiles the schema of `--schema` alone, to the output file or to `--out-schema`.

We say that a schema is *non-vacuous* if it has at least one request environment: some action of
the schema applies to some principal type and some resource type. No request conforms to a schema
that is not non-vacuous, and every compile form rejects such a schema, even with an empty policy
set, with the error `cedarc: schema has no request environment: no action applies to a principal
type and a resource type`. The schema `entity U; action a;` is an example: the action `a` has no
`appliesTo`.

`cedarc relink` adds the links of a links file to a compiled policy set with templates, and removes the links
of the `--remove` ids, without compiling the policies again. The links file is a protobuf
`PolicySet`, or a `links.json` (see `--links` below) when the file name ends in `.json`. A
`--remove <id>` may come before, between or after the files. `<schema.cesc>` is the compiled schema
of the schema the compiled policy set was compiled for.

- The options of the compile forms come in any order, each at most once.
- The format of a file comes from its extension: policies `.cedar` (Cedar text), `.json`
  (cedar-policy's JSON policy-set format), `.pb` (protobuf `PolicySet`); schema `.cedarschema`,
  `.json`, `.pb` (protobuf `Schema`). `--policies-format` and `--schema-format` override it.
- `--links` is a JSON array in the shape of the template links of the JSON policy-set format
  (`templateId`, `newId`, `values`). It is read only with Cedar text policies; the JSON and protobuf
  policy sets carry their links.
- The input hash in the metadata of the compiled policy set is the SHA-256 of the policies file as given; with
  `--links`, the SHA-256 of `u64 len(policies) ‖ policies ‖ u64 len(links) ‖ links`, lengths
  little-endian (`cedarc::input_hash`). The schema is not hashed; the schema id ties the compiled policy set to
  its schema.
- `--trusted-cesc` types the policies with the schema decompiled from the tables of a `.cesc`
  (`cedarc::schema_of_cesc`), and the schema id of the compiled policy set is the one in the header of the
  `.cesc`. The `.cesc` is assumed to come from `cedarc`, that is, to hold the tables of a
  well-formed schema (`FromCompileSchema`, `../spec/CedarcSpec/Exec/Provenance.lean`). `cedarc` does
  not check it: the typing pass uses the tables to omit run-time checks, so other tables can change
  decisions. The one check made is that the id in the header is the SHA-256 of the tables. Checking
  where a `.cesc` comes from and that it is not corrupted, for example with a signature, is up to
  whoever runs `cedarc` or `cedarx`. `--trusted-cesc` excludes `--schema`, `--schema-format` and
  `--out-schema`. The forms with `--schema <file>` do not rely on this assumption.

`-h`, `--help` and `help` print the usage and exit with 0; `-V` and `--version` print the version.
No argument, or arguments that match no form, print the usage on standard error and exit with 1.
Errors are written to standard error as `cedarc: <message>` and exit with 1.

The Lean `cedarc` (`../spec/Cli/Cedarc.lean`) has the same command line, usage text, messages and
exit codes, and reads only the protobuf format (`pb`): a schema, a policy set or a links file in
another format is an error, and so is `--links`. On protobuf inputs, the two write the same bytes;
`../cedarx-integration/tests/cli_diff.rs` compares them.

Before a compiled policy set is written, `cedarc::check_limits` decodes it with the decoder of the `cedarx`
kernel. The check rejects a compiled policy set whose programs exceed the limits of the format
(`../docs/BYTECODE_DESIGN.md` §4.5) or do not verify, whose program is not of the requested kind,
or whose strings are not UTF-8. The compiler can write such a compiled policy set, since its encoder fails only
on what the format cannot express. A failure is reported as `the compiled policy set exceeds the limits`, as in
the Lean tool.

## Library

```rust
let (schema, _) = cedar_policy::Schema::from_cedarschema_str(&schema_text)?;
let policies: cedar_policy::PolicySet = policy_text.parse()?;
let hash: [u8; 32] = cedarc::input_hash(&policy_bytes, None).try_into().unwrap(); // the caller hashes its input
let artifact: Vec<u8> = cedarc::compile(&policies, &schema, cedarc::Kind::Decision, hash)?;
let cesc: Vec<u8> = cedarc::compile_schema_from(&schema)?;
```

- `compile(&PolicySet, &Schema, Kind, [u8; 32])` returns the compiled policy set of the policy set, with no
  payload. The caller provides a 32-byte hash of its input, which is written as the input hash of the
  compiled policy set. To get the bytes of `cedarc --policies <p.pb> --schema <s>`, pass
  `cedarc::input_hash(&contents_of_p_pb, None)`, a `Vec<u8>` of 32 bytes, converted with `try_into()`.
- `compile_schema_from(&Schema)` returns the bytes that `cedarc --schema <s> <output.cesc>` writes.
- `Format` (`Cedar`, `Json`, `Protobuf`; `FromStr` and `as_str` use the names `cedar`, `json`, `pb`), `parse_policies`
  and `parse_schema` read the formats of the command line.
- `compile` is `from_ast`, then `compile_policy_set_encoded`, then `check_limits`. `from_pb` replaces
  `from_ast` for a protobuf `ValidationRequest` (the input of the Lean tools of `../spec`, not of
  the command line). `compile_schema` and `relink` are the other two modes of the command line. `relink` returns `RelinkError`; the other functions return
  `CompileError`, an enum of `Input`, `Schema`, `Compile`, `Limits` and `Relink`, whose `Display`
  is the message printed by the command line. Both implement `Debug`, `Display` and `Error`.

The library and its tests depend on `cedarx-kernel` and not on `cedarx`. The tests that need both
`cedarc` and `cedarx` (the differential tests against Lean and the command line on the benchmark
cases, which use the fixtures of `cedarx-integration`) are in `../cedarx-integration`.

## Tests

`cargo test --release` runs `tests/dump.rs`, `tests/input.rs` and the tests of the kernel
(`kernel/tests`). `tests/dump.rs` compares the output with `cedarc-dump`, built in `../spec`; the
header of the file gives the environment variable for its path. `tests/input.rs` needs no Lean
executable.

The differential tests against the Lean executables, on the cases of `../docs/DESIGN.md` §6
(`$CEDAR_EXAMPLES`, `$CEDAR_BENCHMARKING_CORPUS`), and the tests of the command line use the fixtures
of `cedarx`, so they are in `../cedarx-integration`. Run them with `cargo test --release` in that
directory. The header of each test file lists the Lean executables it needs and the environment
variables for their paths.
