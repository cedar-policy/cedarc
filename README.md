<p align="center">
  <img src="docs/figures/cedarc.svg" alt="cedarc" width="360">
</p>

<p align="center">
  <a href="https://github.com/cedar-policy/cedarc/actions/workflows/ci.yml"><img src="https://github.com/cedar-policy/cedarc/actions/workflows/ci.yml/badge.svg" alt="CI"></a>
  <a href="https://github.com/cedar-policy/cedarc/actions/workflows/nightly.yml"><img src="https://github.com/cedar-policy/cedarc/actions/workflows/nightly.yml/badge.svg" alt="Nightly"></a>
</p>

# Cedar Compiled Policies

`cedarc` compiles a [Cedar](https://www.cedarpolicy.com) policy set, for a Cedar schema, to a
bytecode program. `cedarx` loads the program and executes it to authorize requests. The goal of
the project is faster authorization for Cedar users, with the same responses as Cedar.

We prove, in Lean and with Verus and Aeneas for the Rust code, that on requests and entities that
conform to the schema and meet the other hypotheses of the theorems, the result is the response of
Cedar's authorizer as defined in the Cedar Lean specification: the decision, the determining
policies and the erroring policies. The theorems are stated in "Proven guarantees" below. Their
hypotheses, the trusted components and the parts that are not proved are listed in
[`GUARANTEES.md`](GUARANTEES.md).

## Quick start

Building needs stable Rust. Building `cedarc` also needs `protoc`, for cedar-policy's protobuf
support. The crates are not on crates.io: install and depend on them from this Git repository.

Install `cedarc`, then compile a policy set and its schema. The commands run in a copy of
[`demo/example`](demo/example), a photo-sharing policy set:

```console
$ cargo install --git https://github.com/cedar-policy/cedarc cedarc
$ cedarc --schema schema.cedarschema --policies policy.cedar --out-schema schema.cesc full.cepa
```

We call the `.cepa` file (`full.cepa`) a *compiled policy set*, and the `.cesc` file
(`schema.cesc`) a *compiled schema*. The runtime needs both: it checks entities and requests
against the compiled schema. Besides Cedar text, `cedarc` reads cedar-policy's JSON and protobuf
formats ([`cedarc/README.md`](cedarc/README.md)).

Add `cedarx` to a Rust program:

```toml
[dependencies]
cedarx = { git = "https://github.com/cedar-policy/cedarc" }
```

Load the compiled policy set with its compiled schema, load the entities, and ask whether alice can view her
photo:

```rust
use cedarx::{CompiledSchema, EntityUid, PolicySet, Request, Store, Value};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let schema = CompiledSchema::from_bytes(&std::fs::read("schema.cesc")?)?.into_shared();
    let set = PolicySet::from_bytes(&schema, &std::fs::read("full.cepa")?)?;
    let store = Store::from_json(&schema, &std::fs::read_to_string("entities.json")?)?;
    let request = Request::new(
        EntityUid::parse_type("User", "alice"),
        EntityUid::parse_type("Action", "view"),
        EntityUid::parse_type("Photo", "beach.jpg"),
    )
    .context("authenticated", true)
    .context("source_ip", Value::ip("192.168.1.20")?);
    let response = set.is_authorized(&store, &request)?;
    // Allow ["policy0"]
    println!("{:?} {:?}", response.decision, response.determining_ids(&set).collect::<Vec<_>>());
    Ok(())
}
```

Every input is checked against the compiled schema. `PolicySet::from_bytes` rejects a compiled policy set
compiled for another schema, `Store::from_json` rejects entities that do not conform to the
schema, and `is_authorized` rejects a request that does not conform before it runs the program.
[`cedarx/README.md`](cedarx/README.md) describes the rest of the API: the decision program,
reloading a relinked compiled policy set, swapping sets while requests run, and the loader options.
"Compile, run and relink a policy set" below covers templates and links.

The format of the compiled policy set is version 1. The theorems assume a 64-bit target. The Rust crates pin
`cedar-policy =4.16.0`. The slicing and entity-overlay APIs of `cedarx` are experimental and may
change; they are off by default, and the cargo features `slicing`, `overlay` or `experimental`
enable them.

## Components

There are three components ([`docs/DESIGN.md` Definition 1](docs/DESIGN.md#def-components)).
Each has an implementation in Lean and one in Rust; the Rust one is the one to use. Each Rust
implementation has a *kernel*, a crate in `kernel/` that we verify, and
a *main crate* around it, which we test and do not verify.

- **cedarc**, the compiler. It compiles a policy set, once for a schema, to one of two programs:
  the *full program* (`cedarc --full`), whose result is Cedar's whole response (the decision, the
  determining policies and the erroring policies), or the *decision program*
  (`cedarc --decision`), whose result is the decision only. For a set with templates,
  `cedarc relink` changes the links without compiling the policies again; the compiled policy set it
  writes is the compiled policy set of a compile of the new set, with the input hash of the starting
  compiled policy set (under the conditions of `GUARANTEES.md` §3). The Lean implementation is cedarc-spec (`spec/CedarcSpec`), about which we state the
  compiler theorems. The Rust implementation is the `cedarc` executable (`cedarc/`). We prove
  that its kernel `cedarc-kernel`, when it returns, returns the bytes cedarc-spec returns. The
  differential tests compare the Rust `cedarc` with the Lean `cedarc` executable
  (`spec/.lake/build/bin/cedarc`).
- **cedarx**, the runtime. It loads a compiled policy set and authorizes requests with it. The VM runs
  programs in a loop with its own stack, and the loaders reject values nested more than 128 levels
  deep, so authorization does not overflow the native stack however deep the policies are; only
  compiling with `cedarc` recurses on them. The Rust
  implementation is the crate `cedarx` (`cedarx/`); the Lean implementation is the Lean VM
  (`spec/CedarxSpec`, the `cedarx-spec` executable). We prove that the kernel `cedarx-kernel`
  simulates the semantics of the bytecode (`InstrSem`, `ProgSem`), and that the Lean VM
  implements that semantics.
- **cedarz**, the symbolic VM. It runs a compiled policy set on a *partial input*, in which any part of
  the request or of the entity store may be unknown, and returns *leaves*: pairs of a guard and
  an outcome, both terms over the unknowns. It does on compiled programs what TPE, Cedar's
  partial evaluation, does on policies (`docs/symbolic-vm-design.md` §15 compares the two). We
  prove the Lean implementation, cedarz-spec (`spec/CedarzSpec`, the `cedarz-spec` executable),
  sound against the program semantics. We prove that the kernel `cedarz-kernel` of the Rust
  implementation (`cedarz/`), when it returns, returns the leaves cedarz-spec returns.

## Proven guarantees

We use the terms of [`docs/DESIGN.md`](docs/DESIGN.md#15-definitions) §1.5: a request and entities
*conform* to a schema if they are an instance of one of its request environments, they are
*canonical* if their sets and maps are sorted and duplicate-free (`InputsCanonical`), and the
entities are *closed* if the ancestors of an ancestor of an entity are ancestors of that entity
(`es.Transitive`). A schema is *non-vacuous* if it has at least one request environment; both
`cedarc` executables reject every other schema, since no request conforms to it.

- **Compilation.** For every well-formed, non-vacuous schema and every policy set that
  cedar-spec's `validate` accepts, the Lean compiler accepts the policy set
  (`validated_compiles`). Writing the compiled policy set fails beyond the limits of
  `GUARANTEES.md` §5. For links, `cedarc` follows cedar-spec's `validatePolicy`, which disagrees
  with cedar-policy 4.16 in both directions (`GUARANTEES.md` C3).
- **Authorization.** On every request and every set of entities that conform to the schema and are
  canonical, the Lean VM, on the program of the Lean compiler, returns the response of the Cedar
  Lean spec's `isAuthorized` (full program) or its decision (decision program), or runs out of
  memory (`authorization_correct`, `decision_correct` and their `_t` variants for templates and
  links). The cedarx kernel does the same from the bytes of the compiled policy set, for closed
  entities and both load paths (`end_to_end`, `end_to_end_decision`). On the checked path
  (`PolicySet`, `Store`, `Session`) the kernel's checks against the compiled schema replace
  conformance, the response is Cedar's on the entities with the schema's action entities added
  (`GUARANTEES.md` §1), and canonical Cedar inputs related to the packed request and store exist
  (`end_to_end_checked_packed`); `end_to_end_proto_checked_preq` starts from the protobuf bytes
  of the request and the entities.
- **Rust compiler.** If `cedarc-kernel` returns bytes, they are the bytes of the Lean function of
  the same mode, for any hash (`rust_cedarc_policy_set_encoded`, `rust_cedarc_schema`,
  `rust_cedarc_relink`). Conversely, under the limits and size bounds of `GUARANTEES.md` A7, the
  kernel returns bytes whenever the Lean function does (`rust_cedarc_policy_set_encoded_complete`,
  `rust_cedarc_schema_total`, `compile_relink_total`), and in particular on every policy set that
  validates for a well-formed, non-vacuous schema (`rust_cedarc_accepted_complete`). Composed with
  cedarx in `verif/`, under the same bounds and for metadata with no section: the Rust `cedarc`
  returns the compiled schema and policy set, and the cedarx kernel decodes them and, on every
  canonical request and canonical, closed store that pass the checks, returns Cedar's response or
  decision on the same store with the schema's action entities added, or runs out of memory
  (`cedarc_cedarx_end_to_end_complete` and its three variants).
- **Symbolic VM.** On every concrete input consistent with the partial one, the guard of some leaf
  holds, and every leaf whose guard holds has the outcome of the program (`runSym_sound`;
  `run_sym_full_sound` and `run_sym_decision_sound` for `cedarz-kernel`, under the assumptions
  `InputR` and `ArenaOK` on the partial input).

The main crates around the kernels, the conversion of the inputs of `cedarc`, the protobuf
encoder of cedar-policy, the readers of the Lean reference executables, and the tools (Lean, Charon,
Aeneas, Verus) are tested or trusted, not proved. The caller has to ensure that the `.cepa` and
the `.cesc` are the files that `cedarc` wrote, since the runtime checks no checksum of the
content of either file. [`GUARANTEES.md`](GUARANTEES.md) states every assumption (A1 to A7), the
conditions on the caller's side (C1 to C3) and every known gap; `scripts/verify_all.sh` runs every
proof check ("Build and test" below), and the axioms of the top-level theorems are checked on every
build (the `Axioms.lean` files).

## Compile, run and relink a policy set

A *template* is a policy with the slots `?principal` and `?resource`, and a *link* is a template
with its slots filled, under a policy id of its own.

The example is the policy set of `demo/example`, which ends with the template `shared-view` and
has no link. The policies of `demo/example/policy.cedar` are named by their `@id` annotations, which
cedar-policy's text parser does not use as policy ids; `demo encode` writes the policy set with these
ids as a protobuf `PolicySet`, which `cedarc` compiles. From the repo root:

```console
$ demo/demo.sh build      # cedarc and the demo driver (cargo)
$ demo/rust/target/release/demo encode demo/example demo/out
wrote demo/out/policies.pb (800 bytes): 5 policies + 1 template
wrote 8 requests to demo/out/requests
$ cedarc/target/release/cedarc --schema demo/example/schema.cedarschema --policies demo/out/policies.pb --out-schema demo/out/schema.cesc demo/out/full.cepa
```

The first half of `cedarx-integration/examples/walkthrough.rs` loads the compiled policy set with its
compiled schema and the entities, with the default features of `cedarx`, and computes the
decision for bob viewing alice's private photo:

```rust
    // Load the compiled schema once (it is shared, behind an Arc), then the
    // compiled policy set, and check the entities once.
    // entities.json need not list the schema's action entities: the checked
    // runs read them from the compiled schema.
    let full = read(out.join("full.cepa"))?;
    let cesc = read(out.join("schema.cesc"))?;
    let schema = CompiledSchema::from_bytes(&cesc)?.into_shared();
    let mut set = PolicySet::from_bytes(&schema, &full)?;
    let entities = read_to_string(example.join("entities.json"))?;
    let store = Store::from_json(&schema, &entities)?;

    // Can bob view alice's private photo?
    let request = Request::new(
        EntityUid::parse_type("User", "bob"),
        EntityUid::parse_type("Action", "view"),
        EntityUid::parse_type("Photo", "whiteboard.jpg"),
    )
    .context("authenticated", true)
    .context("source_ip", Value::ip("192.168.1.21")?);
    println!("{:?}", set.is_authorized(&store, &request)?.decision);
```

The links file is a cedar-policy `PolicySet` in protobuf that holds the link and its template.
"Relink from Rust" below writes one for this example, and the commands below need it. The first
relink adds the link. The second removes it, and its output is `full.cepa` byte for byte: we
prove that a relink writes the compiled policy set of a compile of the new set, with the input hash of the
starting compiled policy set (`compileRelink_eq`, `docs/DESIGN.md` §3.1), for the compiled policy sets and ids that
`GUARANTEES.md` §3 lists under `cedarc relink`.

```console
$ cedarc/target/release/cedarc relink demo/out/full.cepa demo/out/schema.cesc demo/out/links.pb demo/out/linked-cli.cepa
$ : > demo/out/empty.pb
$ cedarc/target/release/cedarc relink --remove bob-whiteboard demo/out/linked-cli.cepa demo/out/schema.cesc demo/out/empty.pb demo/out/unlinked.cepa
$ cmp demo/out/unlinked.cepa demo/out/full.cepa
```

## Relink from Rust

Relinking from Rust calls the `cedarc` library. `cedarx` does not depend on `cedarc`, so the
example is in `cedarx-integration`, the crate for code that uses both. The second half of
`cedarx-integration/examples/walkthrough.rs` writes the links file, relinks through
`cedarx_integration::relink_bytes` (`cedarc::relink` in process), reloads the new compiled policy set for
the same compiled schema (`PolicySet::reload`), and computes the decision again. From the repo
root, after the commands above:

```console
$ (cd cedarx-integration && cargo run -q --release --example walkthrough -- ../demo/example ../demo/out)
Deny
Allow
$ cmp demo/out/linked.cepa demo/out/linked-cli.cepa
```

The `cmp` shows that this compiled policy set and the one of the command line above are the same bytes.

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

    // Relink the compiled policy set (no link removed), load it for the same compiled
    // schema, and ask again. The store checked above stays checked.
    let linked = cedarx_integration::relink_bytes(&full, &cesc, &links, &[])?;
    write(out.join("linked.cepa"), &linked)?;
    set.reload(&linked)?;
    println!("{:?}", set.is_authorized(&store, &request)?.decision);
```

With the default features, a program can load a compiled policy set, authorize, decide and reload, and
can swap a set by keeping it in an `ArcSwap<PolicySet>`. Drop the `Session` before a reload,
since it borrows the set. Compiling is not part of the default API of `cedarx`: run the `cedarc`
binary, or call `cedarc::compile` from the `cedarc` crate. The full list is in the section
"Capabilities with default features" of `cedarx/README.md`.

`cedarc --decision` writes the decision program, which `PolicySet::<kind::DecisionProgram>` loads
and `decide` runs. The Rust API is described in `cedarx/README.md`. In `docs/DESIGN.md`, §3.1 states
the theorems, §4 describes the checks of `PolicySet` and §9.2 the compilation of templates and
links. The format of the compiled policy set is in §4.2 of `docs/BYTECODE_DESIGN.md`.

## Layout

| directory | contents |
|---|---|
| `spec/` | Lake package `spec`: the libraries `CedarcSpec` (the compiler and its proofs), `CedarxSpec` (the bytecode, its semantics, the Lean VM and its proofs), `CedarzSpec` (the symbolic VM and its proofs) and `CedarxProto` (the specification of the protobuf loader), the executables `cedarc` (the Lean compiler, the reference of the Rust one), `cedarc-dump`, `cedarx-spec` and `cedarz-spec` and three checkers, tests and a benchmark. See `spec/README.md`. |
| `cedarc/` | the Rust compiler: crate `cedarc` (the `cedarc` executable, and the conversion of the protobuf `ValidationRequest` or of cedar-policy's values into the kernel's types) and its kernel `cedarc-kernel` (`kernel/`, checked with Verus); `verif/`, the Lean package that proves the kernel, translated by Aeneas, against `CedarcSpec`. The differential tests against the Lean `cedarc` are in `cedarx-integration/`. See `cedarc/README.md` and `docs/CEDARC_RUST.md`. |
| `cedarx/` | the Rust runtime: crate `cedarx` and its kernel `cedarx-kernel` (`kernel/`, checked with Verus); `verif/`, the Lean package that proves the kernel, translated by Aeneas, against `CedarxSpec` and Cedar's spec; tests and benchmarks. See `cedarx/README.md`. |
| `cedarz/` | the Rust symbolic VM: crate `cedarz` and its kernel `cedarz-kernel` (`kernel/`, checked with Verus), which reuses the cedarx kernel; `verif/`, the Lean package that proves the kernel against `CedarzSpec`; the example catalog of partial inputs (`catalog/`), tests and a comparison with TPE. See `cedarz/README.md`. |
| `cedar-common/` | the parsers of the extension types (`decimal`, `ip`, `datetime`, `duration`) shared by the kernels: crate `cedar-common-kernel` (`kernel/`, checked with Verus) and `verif/`, the Lean package that proves them equal to Cedar's parsers. |
| `verif/` | the Lean package `Verif`, which requires `cedarc/verif` and `cedarx/verif` and proves the theorems that compose them: the cedarx kernel on the compiled policy set and the compiled schema of the Rust `cedarc` (`Verif/EndToEnd.lean`). |
| `cedarx-integration/` | the tests, examples and benchmarks that need both `cedarc` and `cedarx`, among them the differential tests against cedar-policy and the Lean executables, and the walkthrough above. See `cedarx-integration/README.md`. |
| `benches/` | the fixtures of the differential tests and the benchmarks: a schema, a policy set, entities, and requests (`queries/`) or one request (`request.json`). |
| `demo/` | a demo that compiles a policy set with `cedarc` and runs it on both runtimes; its policy set, `demo/example`, is the one of the walkthrough above. See `demo/README.md`. |
| `scripts/` | `verify_all.sh`, the checks below in one run; `check_guarantees.sh`, which checks that every name `GUARANTEES.md` cites exists and that every theorem it names has an axiom guard; `check_no_sorry.sh`. |
| `docs/` | `DESIGN.md` (the pipeline and interface, the top-level theorems, checking inputs against the schema in §4, the tests in §5, the performance numbers in §6, templates in §9), `COMPILER_DESIGN.md` (cedarc: merged typing, expression compiler, the two compilation paths, assembler, their proofs), `COMPILER_PASSES.md` (the compiler as a pipeline of passes), `CEDARC_RUST.md` (the Rust `cedarc` and its refinement proofs), `BYTECODE_DESIGN.md` (cedarx: the bytecode, its semantics, the Lean and Rust VMs, their proofs), `MULTI_POLICY_SET.md` (`MultiPolicySet`), `ENTITY_OVERLAY_DESIGN.md` and `SLICING_DESIGN.md` (the experimental overlay and slicing APIs) and `symbolic-vm-design.md` (cedarz and the comparison with TPE). |
| `GUARANTEES.md` | the assumptions of the theorems, the entry points and their theorems, and every known gap. |

## Build and test

`scripts/verify_all.sh` runs every proof and test check below, in order and with the environment
each needs. It stops at the first failure and prints one line per check. It also checks that the
Aeneas translations in `cedarx/verif/CedarxKernel`, `cedarz/verif/CedarzKernel` and
`cedarc/verif/CedarcKernel` are the output of Aeneas on the current Rust. With the Lake caches in place
it takes about 13 minutes; on a clean cache it takes hours, because Lake builds Mathlib.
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
$ cd verif && lake build                        # the Rust cedarc and the cedarx kernel, end to end
```

The tests and benchmarks of `cedarx` are in "Benchmarks and internals" below.

The checks need the following tools; `.github/workflows/nightly.yml` installs and builds all of
them.

- Lean `v4.36.0` for the Lean packages (each has a `lean-toolchain`). If the shell exports the
  libraries of another Lean, unset `LD_LIBRARY_PATH`, `DYLD_LIBRARY_PATH` and `LEAN_LIB_DIR`, or
  Lake loads them.
- Aeneas at the revision pinned in `cedarx/verif/lakefile.lean`, and Charon at its `charon-pin`
  with the Rust toolchain `nightly-2026-09-17`. `scripts/verify_all.sh` reads the Aeneas checkout,
  with Charon in its `charon/`, from `$AENEAS_DIR`.
- Verus `0.2026.10.18.7d82994` (Rust toolchain `1.99.1`) and Z3 4.16.0, in `$VERUS_Z3_PATH` or on
  `PATH`. The Z3 bundled with Verus needs glibc 2.38 or newer.

If a `lake build` stops with `failed to read file '….olean', incompatible header`, the cached
oleans of a package were built by another Lean: delete the `.lake/build` directory that the
message names (for a dependency, for example
`cedarx/verif/.lake/packages/Cedar/cedar-lean/.lake/build`) and build again. `cedarz/verif` uses
the packages of `cedarx/verif/.lake/packages`.

Compile a policy set and run it:

```console
$ cd demo && ./demo.sh build && ./demo.sh all
```

The differential tests and the benchmarks read two sets of inputs in place; they are not copied
into this repository. The use cases of
[cedar-examples](https://github.com/cedar-policy/cedar-examples) come from the checkout named by
`$CEDAR_EXAMPLES`. The tasks of cedar-benchmarking (the `cbm/...` cases) come from the `corpus/`
directory of [cedar-spec](https://github.com/cedar-policy/cedar-spec) named by
`$CEDAR_BENCHMARKING_CORPUS`. CI checks both out at the revisions pinned in
`.github/workflows/ci.yml`.

## Benchmarks and internals

The tests and benchmarks that use both the compiler and the runtime are in `cedarx-integration`,
which depends on `cedarc` and `cedarx` (neither depends on it). They use the unchecked types and
the low-level items that the non-default `internals` feature of `cedarx` exposes. They are for
work on cedarx, not for users of its API:

```console
$ cd cedarc && cargo build --release            # the compiler binary, for the tests of the command line
$ cd cedarx-integration && cargo test --release --features experimental   # needs the Lean executables, $CEDAR_EXAMPLES and $CEDAR_BENCHMARKING_CORPUS; differential tests against cedar-policy and the Lean cedarc
$ cd cedarx-integration && cargo run --release --example bench
```

The section "Benchmarks and internals" of `cedarx/README.md` describes the features `internals`,
`turbo` and `turbo-memo`, and the scripts that regenerate the tables of `docs/DESIGN.md` §6.
