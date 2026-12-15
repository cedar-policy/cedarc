<p align="center">
  <img src="docs/figures/cedarc.svg" alt="cedarc" width="360">
</p>

<p align="center">
  <a href="https://github.com/cedar-policy/cedarc/actions/workflows/ci.yml"><img src="https://github.com/cedar-policy/cedarc/actions/workflows/ci.yml/badge.svg" alt="CI"></a>
  <a href="https://github.com/cedar-policy/cedarc/actions/workflows/nightly.yml"><img src="https://github.com/cedar-policy/cedarc/actions/workflows/nightly.yml/badge.svg" alt="Nightly"></a>
</p>

# Cedar Compiled Policies

The `cedarc` compiler lets you compile a [Cedar](https://www.cedarpolicy.com) policy set given a
Cedar schema to a custom bytecode. `cedarx` can load that bytecode and execute it to answer authorization
requests. The goal of this project is to provide a performance-focused platform for Cedar users to
run their authorization requests.

The implementations given here focus on provable correctness: we prove, using Lean, Verus and
Aeneas, that on requests and entities that conform to the schema
and meet the other hypotheses of the theorems, the result is exactly the response of Cedar's
authorizer, as defined in the Cedar Lean spec: the decision, the determining policies and the
erroring policies. The theorems are in "Proven guarantees" below; [`GUARANTEES.md`](GUARANTEES.md)
lists their hypotheses, what is trusted and what is not proved.

## Quick start

Building needs stable Rust. Building `cedarc` also needs `protoc`, for cedar-policy's protobuf
support. The crates are not on crates.io: install and depend on them from this Git repository.

Install `cedarc`, then compile a policy set and its schema. The commands run in a copy of
[`demo/example`](demo/example), a photo-sharing policy set:

```console
$ cargo install --git https://github.com/cedar-policy/cedarc cedarc
$ cedarc compile --full --policies policy.cedar --schema schema.cedarschema full.cepa
$ cedarc schema --schema schema.cedarschema schema.cesc
```

We call the compiled policy set (`full.cepa`) an *artifact*, and the compiled schema
(`schema.cesc`) a *compiled schema*. The runtime needs both: it checks entities and requests
against the compiled schema. Besides Cedar text, `cedarc` reads cedar-policy's JSON and protobuf
formats ([`cedarc/README.md`](cedarc/README.md)).

Add `cedarx` to a Rust program:

```toml
[dependencies]
cedarx = { git = "https://github.com/cedar-policy/cedarc" }
```

Load the artifact with its compiled schema, load the entities, and ask whether alice can view her
photo:

```rust
use std::collections::BTreeMap;
use cedarx::{CompiledSchema, EntityUid, IpNet, PolicySet, Request, Session, Store, Value};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let schema = CompiledSchema::from_bytes(&std::fs::read("schema.cesc")?)?.into_shared();
    let set = PolicySet::from_bytes(&schema, &std::fs::read("full.cepa")?)?;
    let store = Store::from_json(&schema, &std::fs::read_to_string("entities.json")?)?;
    let request = Request {
        principal: EntityUid::parse_type("User", "alice"),
        action: EntityUid::parse_type("Action", "view"),
        resource: EntityUid::parse_type("Photo", "beach.jpg"),
        context: BTreeMap::from([
            ("authenticated".to_string(), Value::Bool(true)),
            ("source_ip".to_string(), Value::Ip(IpNet::parse("192.168.1.20").unwrap())),
        ]),
    };
    let mut session = Session::new(&set, &store);
    let response = session.is_authorized(&request)?;
    // Allow ["policy0"]
    println!("{:?} {:?}", response.decision, response.determining_ids(&set).collect::<Vec<_>>());
    Ok(())
}
```

Every input is checked against the compiled schema. `PolicySet::from_bytes` rejects an artifact
compiled for another schema, `Store::from_json` rejects entities that do not conform to the
schema, and `is_authorized` rejects a request that does not conform before it runs the program.
[`cedarx/README.md`](cedarx/README.md) describes the rest of the API: the decision program,
reloading a relinked artifact, swapping sets while requests run, and the loader options.
"Compile, run and relink a policy set" below covers templates and links.

The artifact format is version 1. The theorems assume a 64-bit target. The Rust crates pin
`cedar-policy =4.15.0`. The slicing and entity-overlay APIs of `cedarx` are experimental and may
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
  `cedarc --relink` changes the links without compiling the policies again; the artifact it
  writes is the artifact of a compile of the new set, with the input hash of the starting
  artifact (under the conditions of `GUARANTEES.md` §3). The Lean implementation is cedarc-spec (`spec/CedarcSpec`), about which we state the
  compiler theorems. The Rust implementation is the `cedarc` executable (`cedarc/`). We prove
  that its kernel `cedarc-kernel`, when it returns, returns the bytes cedarc-spec returns. The
  differential tests compare the Rust `cedarc` with the Lean `cedarc` executable
  (`spec/.lake/build/bin/cedarc`).
- **cedarx**, the runtime. It loads an artifact and answers authorization requests. The Rust
  implementation is the crate `cedarx` (`cedarx/`); the Lean implementation is the Lean VM
  (`spec/CedarxSpec`, the `cedarx-spec` executable). We prove that the kernel `cedarx-kernel`
  simulates the semantics of the bytecode (`InstrSem`, `ProgSem`), and that the Lean VM
  implements that semantics.
- **cedarz**, the symbolic VM. It runs an artifact on a *partial input*, in which any part of
  the request or of the entity store may be unknown, and returns *leaves*: pairs of a guard and
  an outcome, both terms over the unknowns. It does on compiled programs what TPE, Cedar's
  partial evaluation, does on policies (`docs/symbolic-vm-design.md` §15 compares the two). We
  prove the Lean implementation, cedarz-spec (`spec/CedarzSpec`, the `cedarz-spec` executable),
  sound against the program semantics. We prove that the kernel `cedarz-kernel` of the Rust
  implementation (`cedarz/`), when it returns, returns the leaves cedarz-spec returns.

## Proven guarantees

We say that a request and entities *conform* to a schema if they are an instance of one of its
request environments, that is, of one of the (principal type, action, resource type) tuples the
schema allows ([`docs/DESIGN.md` Definition 9](docs/DESIGN.md#def-conform)). We say that they
are *canonical* (`InputsCanonical`) if the sets and maps of the context, the attributes, the tags
and the entity map are sorted and duplicate-free, as Cedar's `Set.make` and `Map.make` build them
([Definition 10](docs/DESIGN.md#def-canonical)). We say that the entities are *closed*
(`es.Transitive`) if the ancestors of an ancestor of an entity are ancestors of that entity
([Definition 11](docs/DESIGN.md#def-closed)).

**Compilation.** We prove that the Lean compiler (`compilePolicySet`) accepts every policy set
that cedar-spec's validator (`validate`) accepts on a well-formed schema (`validated_compiles`,
`spec/CedarcSpec/Thm/Compilation.lean`). We do not prove that writing the
artifact succeeds. The encoder (`Wire.encodePolicySet`) fails, for example, on a count, a length
or an operand of `2^32` or more, which the `u32` fields of the format cannot hold
(`docs/BYTECODE_DESIGN.md` §4.5 lists every case). The `cedarc` executables also refuse to write
an artifact beyond the limits of the same section, for example more than `2^30` literal bytes in
one program. For templates and links, `cedarc` follows cedar-spec's link
check `validatePolicy`, which applies the definition for static policies to the linked policy.
cedar-policy 4.15 disagrees with it in both directions: it accepts some links that
`validatePolicy` rejects, and rejects some templates whose links `validatePolicy` accepts
(`GUARANTEES.md` §2).

**Authorization.** We prove the following on every request and every set of entities that
conform to the schema the policies were compiled for and are canonical.

- The Lean VM, on the program of the Lean compiler, returns the response of the Cedar Lean
  spec's `isAuthorized` (full program) or its decision (decision program), or runs out of memory
  (`authorization_correct`, `decision_correct`, and `authorization_correct_t`,
  `decision_correct_t` for a set with templates and links;
  `spec/CedarcSpec/Thm/Authorization.lean`).
- The cedarx kernel does the same from the artifact bytes, when its decoder accepts them, if the
  entities are also closed (`KernelProofs.EndToEnd.end_to_end`, `end_to_end_decision` and their
  `_t` variants, `cedarx/verif`). This holds for both load paths: `PolicySet::from_bytes`, and
  `from_bytes_with` with `optimize: true`, which adds load-time superinstructions. cedar-policy's
  `Entities` are closed, and the loaders of `Store` compute the closure (`build_index`), but we
  prove nothing about entities that are not closed. Two variants change the hypotheses.
  `KernelProofs.CheckedEndToEnd.end_to_end_checked` replaces conformance by the kernel's checks
  against the compiled schema, which `PolicySet` runs. `KernelProofs.ProtoLoad.end_to_end_proto`
  starts from the protobuf bytes of the entities (`Store::from_protobuf`); the extension-string
  parsers on that path are those of `cedar-common-kernel`, which we prove equal to Cedar's
  (`ext_agree`).
- The cedarc kernel, if it returns bytes, returns the bytes of the Lean function of the same mode
  (`compileArtifactH`, `compileSchemaArtifact` after `tablesOf`, `compileRelink`), for any hash
  and on inputs related to the Lean ones (`KernelProofs.EndToEnd.rust_cedarc_artifact`,
  `rust_cedarc_schema`, `rust_cedarc_relink`, `cedarc/verif`). Both `cedarc` executables use
  SHA-256 as the hash (the `sha2` crate and `spec/Cli/Sha256.lean`), so the Rust `cedarc` writes
  the bytes the Lean `cedarc` writes, and the theorems above hold of them. We test, and do not
  prove, that the two SHA-256 implementations compute the same function. We prove the converse
  for `--schema`: if `tablesOf` followed by `compileSchemaArtifact` returns bytes, then `tables_of`
  and `compile_schema_artifact` return those bytes, provided they fit in a `Vec` and the schema
  has at most `Usize.max` environments (`rust_cedarc_schema_total`, `rust_tables_of_total`). We
  prove the converse for `--relink` under two size bounds, on inputs related by `RBytes`, `RLink`
  and `RStr`: if `compileRelink` returns bytes `b`, `b.size ≤ Usize.max` and the digest input has
  at most `Usize.max` bytes, then `compile_relink_1` returns `ok (.Ok (sp, rows, di))`, and for
  every digest `d` that is `H` of `di`, `compile_relink_2` returns `ok (.Ok r)` with `r` related to
  `b` (`compile_relink_total`). We do
  not prove that `cedarc-kernel` returns bytes where `compileArtifactH` (`--full`, `--decision`,
  `--trusted-cesc`) does.
- The symbolic VM is sound: on every concrete input consistent with the partial one, some leaf's
  guard holds, and the outcome of every leaf whose guard holds is the program's outcome
  (`Cedarz.Thm.runSym_sound`, `spec/CedarzSpec/Thm/Sound.lean`).
  `CedarzProofs.run_sym_full_sound` and `run_sym_decision_sound` (`cedarz/verif`) state this of
  `cedarz-kernel` from the artifact bytes, down to the policies' statuses and Cedar's decision,
  if `run_sym` returns leaves and the partial input meets the assumptions `InputR` and
  `ArenaOK`. For the full program, the theorems end at the policies' statuses, not at the
  determining and erroring policies. We verify none of the code around the kernel:
  `cedarz/src/input.rs` builds the partial input, `leaf_decision` and `eval.rs` read the leaves,
  and the index `FastIndex` meets its specification by an argument that is not mechanized.

**Completeness.** The theorems above are partial: they say nothing when a decoder or the kernel
rejects its input. We prove the following converses (`GUARANTEES.md` §3 lists their hypotheses).

- `decode_schema` returns `Ok` on the bytes of the compiled schema (`decode_schema_complete`,
  `decode_schema_enc_complete`), and the packers return `Ok` on canonical values within the size
  limits (`pack_value_complete`, `pack_record_complete`).
- The four extension parsers of `cedar-common-kernel` return `ok` on every input in range
  (`decimal_parse_total`, `ip_total`, `datetime_parse_total`, `duration_parse_total`), and return
  Cedar's value wherever Cedar's parser returns one (`decimal_parse_complete`, `ip_complete`,
  `datetime_parse_complete`, `duration_parse_complete`). `ext_complete` states the second for the
  wrappers of the protobuf loader.
- The programs that the compiler assembles have a consistent stack height at each reachable
  instruction, and `prog::verify` accepts Rust instructions that pair with them
  (`decisionCode_assembled`, `fullCode_assembled`, `verify_accepts`). We prove that the typing
  pass establishes the arity condition `CodeAr` that these theorems take (`typeOfCall_arity`,
  `decisionProg_heights`, `fullProg_heights`).
- `decode_policy_set` returns `Ok` on the bytes of `compileArtifact`, an artifact of static
  policies without templates (`decode_policy_set_complete`). The hypotheses are a 64-bit
  platform, strictly increasing section ids in the metadata, and an input of at most `2^30` bytes.
- `build_index` returns an index, or `TooLarge`, and `TooLarge` only if the item count, the buffer
  or the number of ancestor ids is over its `u32` limit (`build_index_complete`). On a 64-bit
  platform (A4) and for closed entities (`es.Transitive`), when the buffer has at most `2^32 - 1`
  bytes, there are fewer than `2^32 - 2` items and the entities have at most `2^32 - 1` ancestors
  in all, it returns an index (`build_index_complete_sized`). The hypotheses on the
  kernel's entity buffer (`KRel`, distinct keys, `ValidOff`, the lengths of `pst` and `tags`) are
  in `GUARANTEES.md` §3.
- The value layer of the protobuf loader returns `Ok` on every range of bytes that a Lean model of
  the fragment it decodes accepts (`val_both_complete`), when `4 * b.length + 2 ≤ Usize.max`. The
  model does not track the decoded values.
- Lemmas for functions below `compileArtifactH` state that a kernel function returns `ok`. For the
  clone loops (`clone_loop_total`) the lemma takes no size bound; it assumes that the element
  clone returns each element unchanged and that the loop satisfies its unfolding equation. For the byte
  writers of the artifact and the translation of the arena and of the program (`encode_program_total`,
  `to_packed_prog_total`) it holds when the Lean counterpart returns, under size bounds. For
  `canon_tbl_spec` and `drop_nop_jumps_spec` it holds under a bound on a length and does not
  mention a Lean result. These lemmas state totality of single functions. They do not state that
  `compileArtifactH` is total.

**Not proved.** We do not prove the following; the theorems take it as a hypothesis or do not
cover it.

- What the main crates (`cedarx/src`, `cedarz/src`) do around the kernel calls. The theorems take
  it as hypotheses: the `MainCrate*` structures, `LoadProg`, the partial input of cedarz.
- The completeness of `decode_policy_set` on the bytes of `compileArtifactH` for an artifact with
  templates (the readers of the templates, rows, forbids and links sections), and on bytes that
  the encoder does not write.
- The completeness of `proto::entity_loop`, `entities` and `load_entities`. The model of the value
  layer does not include the depth and size limits of `pack_record_in`, which `entity_loop` calls,
  and we do not prove that `pack_record_in` returns without a panic on every argument. We do not
  prove that the loader produces an entity buffer that satisfies the hypotheses of
  `build_index_complete`.
- That `cedarc-kernel` returns bytes on every set the Lean compiler accepts, for `--full`,
  `--decision` and `--trusted-cesc`: `compileArtifactH` is not proved total.
- What the Rust `cedarc` does around its kernel: the decoding with cedar-policy, the conversion
  into the kernel's types, the SHA-256 and the limits check.
- The protobuf decoding of the Lean `cedarc` executable, and the artifact reader of the
  `cedarx-spec` executable (`spec/Cli/Decode.lean`).
- The tools: Lean, Charon, Aeneas and Verus.

**The caller's side.** Two conditions are not hypotheses of the theorems, and the caller has to
ensure them.

- The artifact comes from a trusted source. The `.cepa` has no checksum: its metadata hash is
  the hash of the compiler's input, and a flipped instruction operand can decode, pass the
  verifier and change answers.
- The compiled schema comes from `cedarc --schema`. The runtime checks only that the id in the
  header of the `.cesc` matches its tables and the artifact's schema id.

`GUARANTEES.md` has the assumptions (A1 to A7), the conditions on the caller's side, and every
gap with its size. `docs/DESIGN.md` §3.1 has the hypotheses, and §3.5 what is not proved and
what is trusted; `docs/symbolic-vm-design.md` §12.5 has what the cedarz theorems do not cover. We
check the axioms of the top-level theorems on every build (`spec/CedarcSpec/Axioms.lean`,
`spec/CedarzSpec/Axioms.lean`, `cedarx/verif/KernelProofs/Axioms.lean`,
`cedarz/verif/CedarzProofs/Axioms.lean`, `cedarc/verif/KernelProofs/Axioms.lean`), and
`scripts/verify_all.sh` runs every proof check ("Build and test" below).

## Compile, run and relink a policy set

We call *template* a policy with the slots `?principal` and `?resource`, and *link* a template
with its slots filled, under a policy id of its own.

The example is the policy set of `demo/example`, which ends with the template `shared-view` and
has no link. This section uses the protobuf form of `cedarc`, which the Lean `cedarc` also has:
it reads a `ValidationRequest` (the schema and the policies), and `demo encode` writes one from
the Cedar text. From the repo root:

```console
$ demo/demo.sh build      # cedarc and the demo driver (cargo)
$ demo/rust/target/release/demo encode demo/example demo/out
wrote demo/out/input.pb (1159 bytes): schema + 5 policies + 1 template
wrote 8 requests to demo/out/requests
$ cedarc/target/release/cedarc --full demo/out/input.pb demo/out/full.cepa
$ cedarc/target/release/cedarc --schema demo/out/input.pb demo/out/schema.cesc
```

The first half of `cedarx-integration/examples/walkthrough.rs` loads the artifact with its
compiled schema and the entities, with the default features of `cedarx`, and computes the
decision for bob viewing alice's private photo:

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

The links file is a cedar-policy `PolicySet` in protobuf that holds the link and its template.
"Relink from Rust" below writes one for this example, and the commands below need it. The first
relink adds the link. The second removes it, and its output is `full.cepa` byte for byte: we
prove that a relink writes the artifact of a compile of the new set, with the input hash of the
starting artifact (`compileRelink_eq`, `docs/DESIGN.md` §3.1), for the artifacts and ids that
`GUARANTEES.md` §3 lists under `cedarc --relink`.

```console
$ cedarc/target/release/cedarc --relink demo/out/full.cepa demo/out/schema.cesc demo/out/links.pb demo/out/linked-cli.cepa
$ : > demo/out/empty.pb
$ cedarc/target/release/cedarc --relink --remove bob-whiteboard demo/out/linked-cli.cepa demo/out/schema.cesc demo/out/empty.pb demo/out/unlinked.cepa
$ cmp demo/out/unlinked.cepa demo/out/full.cepa
```

## Relink from Rust

Relinking from Rust calls the `cedarc` library. `cedarx` does not depend on `cedarc`, so the
example is in `cedarx-integration`, the crate for code that uses both. The second half of
`cedarx-integration/examples/walkthrough.rs` writes the links file, relinks through
`cedarx_integration::relink_bytes` (`cedarc::relink` in process), reloads the new artifact for
the same compiled schema (`PolicySet::reload`), and computes the decision again. From the repo
root, after the commands above:

```console
$ (cd cedarx-integration && cargo run -q --release --example walkthrough -- ../demo/example ../demo/out)
Deny
Allow
$ cmp demo/out/linked.cepa demo/out/linked-cli.cepa
```

The `cmp` shows that this artifact and the one of the command line above are the same bytes.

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

With the default features, a program can load an artifact, authorize, decide and reload, and
can swap a set by keeping it in an `ArcSwap<PolicySet>`. Drop the `Session` before a reload,
since it borrows the set. Compiling is not part of the default API of `cedarx`: run the `cedarc`
binary, or call `cedarc::compile` from the `cedarc` crate. `cedarx/README.md`, "What you can do
with default features", has the full list.

`cedarc --decision` writes the decision program, which `PolicySet::<kind::DecisionProgram>` loads
and `decide` runs. For more detail: `cedarx/README.md` describes the Rust API; `docs/DESIGN.md`
§3.1 has the theorems, §4 the checks of `PolicySet` and §9.2 the compilation of templates and
links; `docs/BYTECODE_DESIGN.md` §4.2 has the artifact format.

## Layout

| directory | contents |
|---|---|
| `spec/` | Lake package `spec`: the libraries `CedarcSpec` (the compiler and its proofs), `CedarxSpec` (the bytecode, its semantics, the Lean VM and its proofs), `CedarzSpec` (the symbolic VM and its proofs) and `CedarxProto` (the specification of the protobuf loader), the executables `cedarc` (the Lean compiler, the reference of the Rust one), `cedarc-dump`, `cedarx-spec` and `cedarz-spec` and three checkers, tests and a benchmark. See `spec/README.md`. |
| `cedarc/` | the Rust compiler: crate `cedarc` (the `cedarc` executable, and the conversion of the protobuf `ValidationRequest` or of cedar-policy's values into the kernel's types) and its kernel `cedarc-kernel` (`kernel/`, checked with Verus); `verif/`, the Lean package that proves the kernel, translated by Aeneas, against `CedarcSpec`. The differential tests against the Lean `cedarc` are in `cedarx-integration/`. See `cedarc/README.md` and `docs/CEDARC_RUST.md`. |
| `cedarx/` | the Rust runtime: crate `cedarx` and its kernel `cedarx-kernel` (`kernel/`, checked with Verus); `verif/`, the Lean package that proves the kernel, translated by Aeneas, against `CedarxSpec` and Cedar's spec; tests and benchmarks. See `cedarx/README.md`. |
| `cedarz/` | the Rust symbolic VM: crate `cedarz` and its kernel `cedarz-kernel` (`kernel/`, checked with Verus), which reuses the cedarx kernel; `verif/`, the Lean package that proves the kernel against `CedarzSpec`; the example catalog of partial inputs (`catalog/`), tests and a comparison with TPE. See `cedarz/README.md`. |
| `cedar-common/` | the parsers of the extension types (`decimal`, `ip`, `datetime`, `duration`) shared by the kernels: crate `cedar-common-kernel` (`kernel/`, checked with Verus) and `verif/`, the Lean package that proves them equal to Cedar's parsers. |
| `cedarx-integration/` | the tests, examples and benchmarks that need both `cedarc` and `cedarx`, among them the differential tests against cedar-policy and the Lean executables, and the walkthrough above. See `cedarx-integration/README.md`. |
| `benches/` | the fixtures of the differential tests and the benchmarks: a schema, a policy set, entities, and requests (`queries/`) or one request (`request.json`). |
| `demo/` | a demo that compiles a policy set with `cedarc` and runs it on both runtimes; its policy set, `demo/example`, is the one of the walkthrough above. See `demo/README.md`. |
| `scripts/` | `verify_all.sh`, the checks below in one run; `check_guarantees.sh`, which checks that every name `GUARANTEES.md` cites exists and that every theorem it names has an axiom guard; `check_no_sorry.sh`. |
| `docs/` | `DESIGN.md` (the pipeline and interface, the top-level theorems, checking inputs against the schema in §4, the tests in §5, the performance numbers in §6, templates in §9), `COMPILER_DESIGN.md` (cedarc: merged typing, expression compiler, the two compilation paths, assembler, their proofs), `COMPILER_PASSES.md` (the compiler as a pipeline of passes), `CEDARC_RUST.md` (the Rust `cedarc` and its refinement proofs), `BYTECODE_DESIGN.md` (cedarx: the bytecode, its semantics, the Lean and Rust VMs, their proofs), `MULTI_POLICY_SET.md` (`MultiPolicySet`), `ENTITY_OVERLAY_DESIGN.md` and `SLICING_DESIGN.md` (the experimental overlay and slicing APIs) and `symbolic-vm-design.md` (cedarz and the comparison with TPE). |
| `GUARANTEES.md` | the assumptions of the theorems, the entry points and their theorems, and every known gap. |

## Build and test

`scripts/verify_all.sh` runs every proof and test check below, in order and with the environment
each needs. It stops at the first failure and prints one line per check. It also checks that the
Aeneas translations in `cedarx/verif/Kernel`, `cedarz/verif/CedarzKernel` and
`cedarc/verif/Kernel` are the output of Aeneas on the current Rust. With the Lake caches in place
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

`cedarx/README.md`, "Benchmarks and internals", describes the features `internals`, `turbo` and
`turbo-memo`, and the scripts that regenerate the tables of `docs/DESIGN.md` §6.
