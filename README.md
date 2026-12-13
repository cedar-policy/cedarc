# Cedar Compiled Policies

Cedar policy sets compiled to bytecode and run on a VM, with a machine-checked
proof that the result is the response of Cedar's authorizer.

Start here: the next section lists the components; "Compile, run and relink a policy set" runs one. What
the theorems assume and what is not proved is in [`GUARANTEES.md`](GUARANTEES.md). The design documents are
in [`docs/`](docs/). The API of `cedarx` is in
[`cedarx/README.md`](cedarx/README.md). The slicing and entity-overlay APIs of `cedarx` are experimental and
may change; they are off by default and enabled by the cargo features `slicing`, `overlay` or `experimental`.
The artifact format is version 1. Platform: the theorems assume a 64-bit target, and the Rust crates pin `cedar-policy =4.15.0`.

There are three components ([`docs/DESIGN.md` Definition 1](docs/DESIGN.md#def-components)):

- cedarc, the Cedar compiler. It compiles a policy set, once for a schema, to
  one of two programs: the full program (`cedarc --full`), whose result is
  Cedar's whole response (the decision, the determining policies and the
  erroring policies), or the decision program (`cedarc --decision`).
  `cedarc --relink` changes the links of a compiled set with templates without
  compiling its policies again, and writes the artifact a compile of the new
  links would. There are two implementations: cedarc-spec, in Lean
  (`spec/CedarcSpec`), the specification, about which the theorems are stated,
  and cedarc, in Rust (`cedarc/`), the `cedarc` executable the tools run. Its
  kernel `cedarc-kernel` is proved to return, when it returns, the bytes
  cedarc-spec returns, and the Lean `cedarc` executable (`spec/.lake/build/bin/cedarc`) is
  the reference of the differential tests.
- cedarx, the Cedar executable runtime. It loads the compiled artifact and
  answers authorization requests. There are two implementations: cedarx, in
  Rust (`cedarx/`), and cedarx-spec, in Lean (`spec/CedarxSpec`, the
  `cedarx-spec` executable). Its kernel `cedarx-kernel` is proved to simulate
  the semantics of the bytecode (`InstrSem`, `ProgSem`), which the Lean VM is
  also proved to implement.
- cedarz, the symbolic VM. It runs the same artifact on a partial input, where
  any part of the request or of the entity store may be unknown, and returns
  leaves: a guard and an outcome, terms over the unknowns. It is the
  counterpart of TPE, Cedar's partial evaluation, on the compiled programs
  (`docs/symbolic-vm-design.md` §15 compares the two). There are
  two implementations: cedarz-spec, in Lean (`spec/CedarzSpec`, the
  `cedarz-spec` executable), proved sound against the program semantics, and
  cedarz, in Rust (`cedarz/`), whose kernel `cedarz-kernel` is proved to
  return, when it returns, the leaves cedarz-spec returns.

## What is proved

A request and entities *conform* to a schema if they are an instance of one of
its request environments (a principal type, an action and a resource type the
schema allows together; Cedar's `InstanceOfWellFormedEnvironment`;
[`docs/DESIGN.md` Definition 9](docs/DESIGN.md#def-conform)). They are
*canonical* (`InputsCanonical`) if the sets and maps of the context, the
attributes, the tags and the entity map are sorted and duplicate-free, as
Cedar's `Set.make` and `Map.make` build them
([Definition 10](docs/DESIGN.md#def-canonical)). The entities are *closed*
(`es.Transitive`) if the ancestors of an ancestor of an entity are ancestors of
that entity ([Definition 11](docs/DESIGN.md#def-closed)).

The Lean compiler (`compilePolicySet`) accepts every set that cedar-spec's validator (`validate`)
accepts on a well-formed schema (`validated_compiles`, `spec/CedarcSpec/Thm/Compilation.lean`);
writing the artifact can still fail, on what the encoding cannot express or, in the `cedarc`
executables, on the limits of `docs/BYTECODE_DESIGN.md` §4.5. For templates and links,
cedar-policy 4.15 and the link check `validatePolicy` disagree in both directions, and `cedarc` follows
`validatePolicy`, that is, the definition for static policies applied to the linked policy
(`GUARANTEES.md` §2). On every
request and every set of entities that conform to the schema the policies were
compiled for and are canonical:

- Compiler and Lean VM (`spec/CedarcSpec/Thm/Authorization.lean`):
  `authorization_correct` (full program) and `decision_correct` (decision
  program), and `authorization_correct_t`, `decision_correct_t` for a set with
  templates and links: the Lean VM returns the response, or the decision, of
  the Cedar Lean spec's `isAuthorized`, or runs out of memory.
- cedarx kernel (`cedarx/verif`): `KernelProofs.EndToEnd.end_to_end`,
  `end_to_end_decision` and their `_t` variants state the same of the kernel,
  from the artifact bytes, when the kernel's decoder accepts them, for both
  load paths (`PolicySet::from_bytes`, and `from_bytes_with` with `optimize: true`, with its
  load-time superinstructions). They also assume that the entities are closed.
  cedar-policy's `Entities` are, and the loaders of `Store` compute the closure
  (`build_index`), but no theorem covers entities that are not closed.
  `KernelProofs.CheckedEndToEnd.end_to_end_checked` replaces conformance by
  the kernel's checks against the compiled schema (`cedarc --schema`), which
  `PolicySet` runs. `KernelProofs.ProtoLoad.end_to_end_proto` starts
  from the protobuf bytes of the entities (`Store::from_protobuf`); the
  parsers of the extension strings it calls are those of
  `cedar-common-kernel`, proved equal to Cedar's (`ext_agree`).
- Symbolic VM: `Cedarz.Thm.runSym_sound` (`spec/CedarzSpec/Thm/Sound.lean`):
  on every concrete input consistent with the partial one, some leaf's guard
  holds and every leaf whose guard holds gives the program's outcome;
  `CedarzProofs.run_sym_full_sound` and `run_sym_decision_sound`
  (`cedarz/verif`) state it of `cedarz-kernel`, from the artifact bytes, down
  to the policies' statuses and Cedar's decision, if `run_sym` returns leaves and the
  partial input meets the assumptions `InputR` and `ArenaOK`. The input is built by
  `cedarz/src/input.rs`, the leaves are read by `leaf_decision` and `eval.rs`, and the
  index `FastIndex` meets its specification by an argument that is not mechanized; none of
  the three is verified, and the full program ends at the policies' statuses and not at the
  determining and erroring lists.
- cedarc kernel (`cedarc/verif`): `KernelProofs.EndToEnd.rust_cedarc_artifact`,
  `rust_cedarc_schema` and `rust_cedarc_relink`: for any hash, on inputs
  related to the Lean ones, if `cedarc-kernel` returns bytes, they are the
  bytes of the Lean function of that mode (`compileArtifactH`,
  `compileSchemaArtifact` after `tablesOf`, `compileRelink`). With the hash
  SHA-256, as both executables use (the `sha2` crate and `spec/Cli/Sha256.lean`; that they compute the
  same function is tested, not proved), these are the bytes the Lean `cedarc`
  writes, so the theorems above, stated about the Lean compiler or those
  bytes, hold of the Rust bytes. That `cedarc-kernel` returns bytes on every
  set the Lean compiler accepts is not proved.

Assumed, not proved: what the main crates (`cedarx/src`, `cedarz/src`) do
around the kernel calls, which the theorems state as hypotheses (the
`MainCrate*` structures, `LoadProg`, the partial input of cedarz); the
completeness of `decode_policy_set`, the protobuf loader and `build_index` (the decoder of the compiled schema and the packers are proved complete); the protobuf decoding of the Lean
`cedarc` executable; what the Rust `cedarc` does around its kernel (the
decoding with cedar-policy, the conversion into the kernel's types, the
SHA-256, the limits check); the artifact reader of the `cedarx-spec` executable
(`spec/Cli/Decode.lean`); and the tools (Lean, Charon, Aeneas, Verus).
Two conditions outside the hypotheses of the theorems are the caller's. The `.cepa` is not checksummed: the metadata hash is of the compiler's
input, and a flipped instruction operand decodes, verifies and changes answers. The `.cesc` is assumed to
come from `cedarc --schema`, and the runtime checks only that its header id matches its tables and the
artifact's schema id. `GUARANTEES.md` lists the assumptions (A1 to A7), the conditions on the caller's side, and every gap with its
size; `docs/DESIGN.md` §3.1 lists the hypotheses, §3.5 what is not proved and what is trusted, and
`docs/symbolic-vm-design.md` §12.5 what the cedarz theorems do not cover. The
axioms of the top-level theorems are checked on every build
(`spec/CedarcSpec/Axioms.lean`, `spec/CedarzSpec/Axioms.lean`,
`cedarx/verif/KernelProofs/Axioms.lean`, `cedarz/verif/CedarzProofs/Axioms.lean`,
`cedarc/verif/KernelProofs/Axioms.lean`).
`scripts/verify_all.sh` runs every check that these statements hold (below).

## Compile, run and relink a policy set

An *artifact* (`.cepa`) is a policy set compiled by `cedarc` for one schema.
A *compiled schema* (`.cesc`) is the schema compiled by `cedarc --schema`; the
runtime uses it to check the entities and each request against the schema. A
*template* is a policy with the slots `?principal` and `?resource`, and a
*link* is a template with its slots filled, under a policy id of its own.

The example is the photo-sharing set of `demo/example`, which ends with the
template `shared-view` and has no link. `cedarc` reads a protobuf
`ValidationRequest` (the schema and the policies); `demo encode` writes one
from the Cedar text. From the repo root:

```console
$ demo/demo.sh build      # cedarc and the demo driver (cargo)
$ demo/rust/target/release/demo encode demo/example demo/out
wrote demo/out/input.pb (1159 bytes): schema + 5 policies + 1 template
wrote 8 requests to demo/out/requests
$ cedarc/target/release/cedarc --full demo/out/input.pb demo/out/full.cepa
$ cedarc/target/release/cedarc --schema demo/out/input.pb demo/out/schema.cesc
```

With default features, `cedarx` loads the artifact with its compiled schema, checks the entities, and asks
whether bob can view alice's private photo. This is the first half of `cedarx-integration/examples/walkthrough.rs`:

```rust
    // Load the compiled schema once (it is shared, behind an Arc), then the
    // artifact, and check the entities once.
    // Store::from_json adds the schema's action entities, which entities.json
    // does not list.
    let full = read(out.join("full.cepa"))?;
    let cesc = read(out.join("schema.cesc"))?;
    let schema = CompiledSchema::from_bytes(&cesc)?.into_shared();
    let mut set = PolicySet::from_bytes(&schema, &full)?;
    let entities = read_to_string(example.join("entities.json"))?;
    let store = Store::from_json(&schema, &entities)?;

    // Can bob view alice's private photo?
    let request = Request {
        principal: EntityUid::parse_type("User", "bob"),
        action: EntityUid::parse_type("Action", "view"),
        resource: EntityUid::parse_type("Photo", "whiteboard.jpg"),
        context: BTreeMap::from([
            ("authenticated".to_string(), Value::Bool(true)),
            ("source_ip".to_string(), Value::Ip(IpNet::parse("192.168.1.21").unwrap())),
        ]),
    };
    let mut session = Session::new(&set, &store);
    println!("{:?}", session.is_authorized(&request)?.decision);
    drop(session);
```

The links file is a cedar-policy `PolicySet` in protobuf, holding the link and
its template; the next section writes one for this example, and the commands below run once `links.pb` exists. A relink from the command line writes the artifact, and
removing the only link gives back `full.cepa`, because a relink writes what a
compile of the new set writes, with the input hash of the artifact it started
from (`compileRelink_eq`, `docs/DESIGN.md` §3.1, for the artifacts and ids that
`GUARANTEES.md` §3 lists under `cedarc --relink`):

```console
$ cedarc/target/release/cedarc --relink demo/out/full.cepa demo/out/schema.cesc demo/out/links.pb demo/out/linked-cli.cepa
$ : > demo/out/empty.pb
$ cedarc/target/release/cedarc --relink --remove bob-whiteboard demo/out/linked-cli.cepa demo/out/schema.cesc demo/out/empty.pb demo/out/unlinked.cepa
$ cmp demo/out/unlinked.cepa demo/out/full.cepa
```

## Relink from Rust

This part calls the `cedarc` library, which `cedarx` does not depend on, so the example is in
`cedarx-integration`, the crate for what uses both. The second half of
`cedarx-integration/examples/walkthrough.rs` writes the links file, relinks through `cedarx_integration::relink_bytes`
(`cedarc::relink` in process), reloads the new artifact for the same compiled schema (`PolicySet::reload`), and asks
again. From the repo root, after the commands above:

```console
$ (cd cedarx-integration && cargo run -q --release --example walkthrough -- ../demo/example ../demo/out)
Deny
Allow
$ cmp demo/out/linked.cepa demo/out/linked-cli.cepa
```

The `cmp` compares this artifact with the one the command line wrote above, which is the same bytes.

```rust
    // Link the template shared-view to bob and the photo.
    let parsed = cedar_policy::PolicySet::from_str(&read_to_string(example.join("policy.cedar"))?)?;
    let template = parsed
        .templates()
        .find(|t| t.annotation("id") == Some("shared-view"))
        .unwrap();
    let mut links = cedar_policy::PolicySet::new();
    links.add_template(template.new_id(cedar_policy::PolicyId::new("shared-view")))?;
    links.link(
        cedar_policy::PolicyId::new("shared-view"),
        cedar_policy::PolicyId::new("bob-whiteboard"),
        HashMap::from([
            (cedar_policy::SlotId::principal(), r#"User::"bob""#.parse()?),
            (cedar_policy::SlotId::resource(), r#"Photo::"whiteboard.jpg""#.parse()?),
        ]),
    )?;
    write(out.join("links.pb"), links.encode()?)?;

    // Relink the artifact (no link removed), load it for the same compiled
    // schema, and ask again. The store checked above stays checked.
    let linked = cedarx_integration::relink_bytes(&full, &cesc, &links, &[])?;
    write(out.join("linked.cepa"), &linked)?;
    set.reload(&linked)?;
    let mut session = Session::new(&set, &store);
    println!("{:?}", session.is_authorized(&request)?.decision);
```

`cedarc` also reads Cedar text, cedar-policy's JSON and protobuf directly, by file extension:
`cedarc compile --full --policies policy.cedar --schema schema.cedarschema [--links links.json] full.cepa`
and `cedarc schema --schema schema.cedarschema schema.cesc`; `cedarc/README.md` has the
grammar. cedarx's default API loads a `.cepa` with its `.cesc` and checks every store and request. With
default features a program can load, authorize, decide and reload (drop the `Session` first, since it
borrows the set), and swap a set by keeping it in an `ArcSwap<PolicySet>`. Compiling is not part of the
default API: run the `cedarc` binary, or call `cedarc::compile` from the `cedarc` crate.
`cedarx/README.md`, "What you can do with default features", has the list.

`cedarc --decision` writes the decision program instead, which
`PolicySet::<kind::DecisionProgram>` loads and `decide` runs. `cedarx/README.md`
describes the Rust API, `docs/DESIGN.md` §3.1 the theorems, §4 the checks of
`PolicySet`, §9.2 how templates and links are compiled, and
`docs/BYTECODE_DESIGN.md` §4.2 the artifact format.

## Layout

| directory | contents |
|---|---|
| `spec/` | Lake package `spec`: the libraries `CedarcSpec` (the compiler and its proofs), `CedarxSpec` (the bytecode, its semantics, the Lean VM and its proofs), `CedarzSpec` (the symbolic VM and its proofs) and `CedarxProto` (the specification of the protobuf loader), the executables `cedarc` (the Lean compiler, the reference of the Rust one), `cedarc-dump`, `cedarx-spec` and `cedarz-spec` and three checkers, tests and a benchmark. See `spec/README.md`. |
| `cedarc/` | the Rust compiler: crate `cedarc` (the `cedarc` executable, and the conversion of the protobuf `ValidationRequest` or of cedar-policy's values into the kernel's types) and its verified core `cedarc-kernel` (`kernel/`, checked with Verus); `verif/`, the Lean package that proves the kernel, translated by Aeneas, against `CedarcSpec`. The differential tests against the Lean `cedarc` are in `cedarx-integration/`. See `cedarc/README.md` and `docs/CEDARC_RUST.md`. |
| `cedarx/` | the Rust runtime: crate `cedarx` and its verified core `cedarx-kernel` (`kernel/`, checked with Verus); `verif/`, the Lean package that proves the kernel, translated by Aeneas, against `CedarxSpec` and Cedar's spec; tests and benchmarks. See `cedarx/README.md`. |
| `cedarz/` | the Rust symbolic VM: crate `cedarz` and its verified core `cedarz-kernel` (`kernel/`, checked with Verus), which reuses the cedarx kernel; `verif/`, the Lean package that proves the kernel against `CedarzSpec`; the example catalog of partial inputs (`catalog/`), tests and a comparison with TPE. See `cedarz/README.md`. |
| `cedar-common/` | the parsers of the extension types (`decimal`, `ip`, `datetime`, `duration`) shared by the kernels: crate `cedar-common-kernel` (`kernel/`, checked with Verus) and `verif/`, the Lean package that proves them equal to Cedar's parsers. |
| `cedarx-integration/` | the tests, examples and benchmarks that need both `cedarc` and `cedarx`, among them the differential tests against cedar-policy and the Lean executables, and the walkthrough below. See `cedarx-integration/README.md`. |
| `benches/` | the fixtures of the differential tests and the benchmarks: a schema, a policy set, entities, and requests (`queries/`) or one request (`request.json`). |
| `demo/` | a demo that compiles a policy set with `cedarc` and runs it on both runtimes; its policy set, `demo/example`, is the one of the walkthrough above. See `demo/README.md`. |
| `scripts/` | `verify_all.sh`, the checks below in one run; `check_guarantees.sh`, which checks that every name `GUARANTEES.md` cites exists and that every theorem it names has an axiom guard; `check_no_sorry.sh`. |
| `docs/` | `DESIGN.md` (the pipeline and interface, the top-level theorems, checking inputs against the schema in §4, the tests in §5, the performance numbers in §6, templates in §9), `COMPILER_DESIGN.md` (cedarc: merged typing, expression compiler, the two compilation paths, assembler, their proofs), `COMPILER_PASSES.md` (the compiler as a pipeline of passes), `CEDARC_RUST.md` (the Rust `cedarc` and its refinement proofs), `BYTECODE_DESIGN.md` (cedarx: the bytecode, its semantics, the Lean and Rust VMs, their proofs), `MULTI_POLICY_SET.md` (`MultiPolicySet`), `ENTITY_OVERLAY_DESIGN.md` and `SLICING_DESIGN.md` (the experimental overlay and slicing APIs) and `symbolic-vm-design.md` (cedarz and the comparison with TPE). |
| `GUARANTEES.md` | the assumptions of the theorems, the entry points and their theorems, and every known gap. |

## Build and test

`scripts/verify_all.sh` runs all of the commands below that check proofs and tests, in order
and with the right environment, stops at the first failure, and prints one line per check. It
also checks that the Aeneas translations in `cedarx/verif/Kernel`, `cedarz/verif/CedarzKernel`
and `cedarc/verif/Kernel` are what Aeneas gives on the current Rust. With the Lake caches in
place it takes about 13 minutes; on a clean cache, hours (Lake builds Mathlib).
`docs/DESIGN.md` §3.6 lists what each check covers and its numbers.

```console
$ scripts/verify_all.sh
$ cd spec && lake build && lake exe tests       # the Lean libraries and all their proofs, and the tests
$ cd spec && lake build cedarc cedarc-dump cedarx-spec cedarz-spec   # the Lean executables, in spec/.lake/build/bin
$ cd cedarc && cargo build --release            # the cedarc that the Rust tests and the demo run
$ cd spec && lake build cedarx-proto-check cedarx-template-check   # checks the Lean protobuf decoder against cedar-spec's, and link validity
$ cd cedar-common/kernel && verus/verify.sh && cargo test --release   # Verus and the tests of the shared parsers
$ cd cedar-common/verif && lake build           # the parsers against Cedar's
$ cd cedarx && cargo test --doc                 # the "Use" snippet of cedarx/README.md
$ cd cedarx && kernel/verus/verify.sh           # Verus on the kernel
$ cd cedarx/verif && lake build                 # the kernel against the Lean spec
$ cd cedarz && cargo test --release --features cedar   # needs cedarc; against cedarx, and the catalog
$ cd cedarz && kernel/verus/verify.sh && kernel/scripts/check.sh   # Verus on the kernel, and the checks of the design §12.3
$ cd cedarz/verif && lake build                 # the kernel against CedarzSpec
$ cd cedarc && cargo test --release --workspace   # the kernel's tests, the input readers and the dump
$ cd cedarc && kernel/verus/verify.sh           # Verus on the kernel
$ cd cedarc/verif && lake build                 # the kernel against CedarcSpec
```

The tests and benchmarks of `cedarx` are in "Benchmarks and internals" below.

The Lean packages need Lean `v4.36.0` (each has a `lean-toolchain`); unset `LD_LIBRARY_PATH`,
`DYLD_LIBRARY_PATH` and `LEAN_LIB_DIR` when the shell exports the libraries of another Lean,
or Lake loads them. The checks of the Rust kernels need Aeneas and Charon at the revision pinned in `cedarx/verif/lakefile.lean` (Charon at its `charon-pin`, with the Rust toolchain `nightly-2026-09-17`), in `$AENEAS_DIR` or on `PATH`, and Verus `0.2026.10.18.7d82994` (Rust toolchain `1.99.1`) with Z3 4.16.0 in `$VERUS_Z3_PATH` or on `PATH`. `.github/workflows/nightly.yml` installs and builds all of them. The Z3 bundled with Verus needs glibc 2.38 or newer. If a `lake build` stops with `failed to read file '….olean',
incompatible header`, the cached oleans of a package were built by another Lean: delete the
`.lake/build` directory that the message names (for a dependency, for example
`cedarx/verif/.lake/packages/Cedar/cedar-lean/.lake/build`) and build again.
`cedarz/verif` shares the packages of `cedarx/verif/.lake/packages`.

Compile a policy set and run it:

```console
$ cd demo && ./demo.sh build && ./demo.sh all
```

Two sets of benchmark inputs are read in place by the differential tests and the benchmarks,
and are not copied into this repository: the use cases of
[cedar-examples](https://github.com/cedar-policy/cedar-examples), from a checkout named by
`$CEDAR_EXAMPLES`, and the tasks of cedar-benchmarking (the `cbm/...` cases), from the `corpus/`
directory of [cedar-spec](https://github.com/cedar-policy/cedar-spec) named by
`$CEDAR_BENCHMARKING_CORPUS`. CI checks both out at the revisions pinned in
`.github/workflows/ci.yml`.

## Benchmarks and internals

The tests and benchmarks that use both the compiler and the runtime are in `cedarx-integration`, which depends on `cedarc` and
`cedarx` (neither depends on it). They use the unchecked types and the low-level items, which the non-default
`internals` feature of `cedarx` exposes. They are for work on cedarx, not for users of its API:

```console
$ cd cedarc && cargo build --release            # the compiler binary, for the tests of the command line
$ cd cedarx-integration && cargo test --release --features experimental   # needs the Lean executables, $CEDAR_EXAMPLES and $CEDAR_BENCHMARKING_CORPUS; differential tests against cedar-policy and the Lean cedarc
$ cd cedarx-integration && cargo run --release --example bench
```

`cedarx/README.md`, "Benchmarks and internals", describes the features `internals`, `turbo` and `turbo-memo`
and the scripts that regenerate the tables of `docs/DESIGN.md` §6.
