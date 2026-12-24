# cedarx

cedarx is the Cedar executable runtime: a stack-based bytecode VM for Cedar policy sets compiled by
`cedarc` (`../cedarc`). It loads a compiled policy set and authorizes requests with it. In this documentation, the
*compiled policy set* is the `.cepa` file written by `cedarc --full` or `--decision`, and the *compiled
schema* is the `.cesc` file written by `cedarc --schema`.

The VM core is the kernel crate `cedarx-kernel` (`kernel/`). It is verified with Verus and translated
to Lean with Aeneas, where it is proved to simulate cedarx-spec, the Lean semantics of compiled
programs (`../spec/CedarxSpec`). The Rust design is described in §6 of `../docs/BYTECODE_DESIGN.md`
and the proofs in §7. The assumptions of the theorems and the gaps are listed in `../GUARANTEES.md`.

The format of the compiled policy set is version 1; the rules for later versions are in §4.3 of
`../docs/BYTECODE_DESIGN.md`.

## Compile a policy set

```console
$ cd ../cedarc && cargo build --release   # target/release/cedarc
```

`cedarc` compiles a policy set and its schema, in Cedar text, cedar-policy's JSON or protobuf:

- `cedarc --schema <file> --policies <file> [--out-schema <output.cesc>] <output.cepa>`: the full
  program, whose result slot `i` holds the status of policy `i`, and with `--out-schema` the
  compiled schema, which `CompiledSchema::from_bytes` loads; cedarx never reads the schema itself;
- the same with `--decision`: the decision program, whose one slot holds the decision;
- `cedarc --schema <file> <output.cesc>`: the compiled schema alone;
- `cedarc relink [--remove <id>]... <input.cepa> <schema.cesc> <links.pb> <output.cepa>`: the compiled policy set
  with the links of `<links.pb>` added and the links `<id>` removed, without compiling the policies again.
  `<links.pb>` can also be a `links.json`.

`../cedarc/README.md` has the grammar, the formats, the input hash and `--trusted-cesc`, which types the
policies from a `.cesc` and trusts the file: a `.cesc` that `cedarc` did not write can change the
decisions (`../GUARANTEES.md` §2). The compiled policy sets compiled from the three formats are the same bytes
except for the input hash in the metadata (`../docs/BYTECODE_DESIGN.md` §4.2), and the compiled
schemas are the same bytes; `../cedarx-integration/tests/formats.rs` checks this on the cases of
`../docs/DESIGN.md` §6.

The Lean `cedarc` (`cd ../spec && lake build cedarc`, `.lake/build/bin/cedarc`) is the specification. It
has the same command line, reads only the protobuf format, and writes the same bytes; the differential
tests of `../cedarx-integration` compare the two.

## Command line

The feature `cli` builds a command-line tool, `cedarx`, which authorizes one request:

```console
$ cargo build --release --features cli   # target/release/cedarx
$ target/release/cedarx --policies ../demo/out/full.cepa --schema schema.cesc \
    --entities ../demo/example/entities.json \
    --principal 'User::"alice"' --action 'Action::"view"' --resource 'Photo::"beach.jpg"' \
    --context '{"authenticated": true, "source_ip": {"__extn": {"fn": "ip", "arg": "192.168.1.20"}}}'
ALLOW
determining policies: owner-access
```

Here `../demo/out/full.cepa` is written by `../demo/demo.sh compile`, and `schema.cesc` by
`cedarc --schema ../demo/example/schema.cedarschema schema.cesc`.

The options come in any order, each once; `--context` is optional (the empty context). The uids are
in Cedar syntax and the context is a JSON object in Cedar's context format, parsed by cedar-policy
without a schema. A value of an extension type is therefore written in its escape form
(`{"__extn": {"fn": "ip", "arg": "10.0.0.7"}}`), not as a plain string. The entities are read by
`Store::from_json`, and the request and the entities are checked against the compiled schema. For an
compiled policy set with the full program, the tool prints the decision, the determining policies and one line
per policy that raised an error; for the decision program, the decision only. The exit code is 0 for
`ALLOW`, 2 for `DENY`, as in the Cedar CLI, and 1 on an error.

## Capabilities with default features

With no features enabled, `cedarx` has no dependency but the two kernel crates, and a program can:

- load a compiled schema, and a compiled policy set of kind full or decision with `PolicySet::from_bytes` (or the `LoadOptions`
  forms), and reject a compiled policy set that does not fit the schema;
- build a `Store` from `Store::new`, `Store::from_json` or `Store::from_protobuf`, checked against the schema;
- authorize and decide on `Session` (`is_authorized`, `is_authorized_into`, `decide`), and, on a request that
  is the protobuf encoding of a `cedar_policy::Request`, with `is_authorized_protobuf`,
  `is_authorized_protobuf_into` and `decide_protobuf`; and read ids from the
  response with `determining_ids` and `erroring_ids`;
- reload a compiled policy set (for example a relinked one) with `set.reload` or `reload_with`. A `Session` borrows the
  set, so drop it before `reload` and make a new one after; `Session::set_store` does not change this;
- swap a whole set while requests run: keep the set in an `ArcSwap<PolicySet>` (the `arc-swap` crate), and
  make a new `Session` from the loaded `Arc` after each swap;
- run several full-program sets of one schema as their union with `MultiPolicySet`.

Other uses need more than the default features. Compiling is not part of `cedarx`: run the `cedarc`
binary (`../cedarc/README.md`), or call `cedarc::compile` from the `cedarc` crate.
`cedarc::compile(&policy_set, &schema, Kind::Full, hash)` returns the bytes of the compiled policy set, with the
caller's hash of its input as input hash. `cedarx` does not depend on `cedarc`, so a program that
compiles and runs policies depends on both. `Store::from_cedar` and the conversions of cedar-policy
values need the feature `cedar`. Slicing and the per-request entity overlay need the experimental
features `slicing` and `overlay`.

## Use

The default API is the checked path. A policy set is loaded with its compiled schema (the `.cesc` of
`cedarc --schema`), a store is checked against that compiled schema when it is built, and every request is
checked before it is authorized. Add `cedarx` as a path dependency; the default features need no other
setup. The files below are in `tests/fixture/doc`; `cargo test --doc` runs this snippet.

```rust
use cedarx::{CompiledSchema, Decision, EntityUid, LoadOptions, PolicySet, Request, Session, Store, Value, kind};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    // The compiled schema is loaded once and shared (an Arc, no lifetime).
    let schema = CompiledSchema::from_bytes(&std::fs::read("tests/fixture/doc/doc_example.cesc")?)?.into_shared();
    // `cedarc` and `cedarc --decision`; the schema id of the compiled policy set must be the schema's.
    let set: PolicySet = PolicySet::from_bytes(&schema, &std::fs::read("tests/fixture/doc/doc_example.cepa")?)?;
    let dset = PolicySet::<kind::DecisionProgram>::from_bytes(
        &schema, &std::fs::read("tests/fixture/doc/doc_example_decision.cepa")?)?;
    // A longer load that makes each request shorter (see "Pick the loader" below).
    let _fast: PolicySet = PolicySet::from_bytes_with(
        &schema, &std::fs::read("tests/fixture/doc/doc_example.cepa")?, &LoadOptions { optimize: true })?;

    // Entities, checked against the schema once (Cedar's entity validation). The store
    // need not list the schema's action entities. `Store::new` takes a Vec<Entity>
    // and `Store::from_protobuf` cedar-policy's protobuf.
    let store = Store::from_json(&schema, &std::fs::read_to_string("tests/fixture/doc/doc_example_entities.json")?)?;

    let request = Request::new(
        EntityUid::parse_type("User", "alice"),
        EntityUid::parse_type("Action", "view"),
        EntityUid::parse_type("Photo", "whiteboard.jpg"),
    )
    .context("authenticated", true)
    .context("source_ip", Value::ip("10.0.0.7")?);

    // One request: Cedar's request validation runs first, then the program.
    assert_eq!(set.is_authorized(&store, &request)?.decision, Decision::Allow);

    // A service worker: one Session per thread, sharing the set and the store.
    let mut session = Session::new(&set, &store);
    // Cedar's request validation runs first: Err(AuthzError::Invalid(e)) if the request does not conform.
    let response = session.is_authorized(&request)?;          // Cedar's Response
    assert_eq!(response.decision, Decision::Allow);
    // `session.is_authorized_into(&request, &mut out)?` writes into one `out: Response` kept
    // across requests, which allocates only to grow `out`.
    let ids: Vec<&str> = session.determining_ids(&response).collect();
    assert_eq!(ids, ["policy0"]);   // cedarc names policies of a Cedar text file policy0, policy1, ..

    let mut dsession = Session::new(&dset, &store);
    let decision = dsession.decide(&request)?;                // decision only, short-circuits
    assert_eq!(decision, response.decision);
    assert_eq!(dset.decide(&store, &request)?, decision);
    Ok(())
}
```

`Response::determining` and `erroring` hold policy indices, not ids. `session.determining_ids(&response)` and
`session.erroring_ids(&response)` give the ids (`erroring_ids` also gives each `CedarError`), as do
`response.determining_ids(&set)` and `response.erroring_ids(&set)` for a response of the one-request call, and
`PolicySet::get(i)` returns the id and effect of policy `i` or `None` at or past `len()`. `policies()`,
`templates()` and `links()` list them. A `Response` belongs to the set that produced it; its indices mean
nothing for another set.

To reload after `cedarc relink`, drop the `Session` first (it borrows the set), call
`set.reload(&std::fs::read("linked.cepa")?)?`, and make a new `Session`; `store` stays checked.

Pick the loader by the number of requests one load serves. `from_bytes` is for one request per load (a
cold start). `PolicySet::from_bytes_with(&schema, .., &LoadOptions { optimize: true })` makes the load longer
and each request shorter, since it rewrites the program at load (`../docs/BYTECODE_DESIGN.md` §6.8).
`../docs/DESIGN.md` §6.1 times batches with `optimize: true`. `from_vec_with` and `reload_with` take the
same options.

`CompiledSchema`, `PolicySet`, `Store` and `MultiPolicySet` are immutable, `Send` and `Sync`. Each
`PolicySet` keeps an `Arc::clone` of the compiled schema, not a copy of its tables, so one
`Arc<CompiledSchema>` loaded once is shared by every set of the schema and by many threads
(`../cedarx-integration/tests/schema.rs`, `shared_compiled_schema_across_threads`). `Session` holds reusable buffers and is per
thread. `PolicySet<kind::FullProgram>` (the default) has `is_authorized`; `PolicySet<kind::DecisionProgram>` has
`decide`. `from_bytes` rejects a compiled policy set of the other kind, and a call on the wrong kind does not compile.

A request can also be given as the protobuf `Request` message of cedar-policy (`Request::encode` of
`cedar_policy::proto::traits::Protobuf`): `session.is_authorized_protobuf(&bytes)`, `is_authorized_protobuf_into`
and, for a decision set, `decide_protobuf`. The methods follow `Store::from_protobuf` in name, with one per
program kind as `is_authorized` and `decide` have. They load the request with the kernel's `load_request`,
then check it against the compiled schema and run the set as `is_authorized` and `decide` do, so the answers
and the errors for a request the schema refuses are those of the methods that take a `Request`. The
loader returns `Err(AuthzError::Protobuf { offset, msg })` for bytes it does not accept: besides malformed
bytes, a message with no principal, action or resource, with a repeated field or a repeated context key, or
with a context expression that is not a value (`../GUARANTEES.md` G17). `MultiSession` has the same two
methods for the full programs; the overlay methods (`*_with_entities`) and the sliced sessions have none.
The theorems are `end_to_end_proto_checked_preq` for a store of `Store::from_protobuf`,
`end_to_end_checked_preq` for a store of `Store::new` and the other loaders,
`end_to_end_many_checked_preq` for `MultiSession`, and their `_decision`, `_t` and `_decision_t` variants
(`../GUARANTEES.md` §3).

`is_authorized` and `decide` return `Err(AuthzError::Vm(failure))` when the VM fails. `failure` is `Fault` (an
operand of the wrong type) or `OutOfMemory` (the working arena exceeds 1 GiB). `VmFailure::OutOfFuel` comes only
from the kernel's fuel-bounded `run_prog`, which the tests use, and never from `Session`. A failure is not
folded into a deny. On the checked path the theorems allow `OutOfMemory` only. The error enums and `Value`
are `#[non_exhaustive]`, so a `match` on them outside the crate needs a `_` arm; `Decision`, `Effect` and
`CedarError` are exhaustive (the rule is in the crate docs). A variant that wraps another error (`AuthzError::Invalid(SchemaError)`,
`SchemaError::Load(EntityLoadError)`, ...) prints that error and has no `source()`.

A request that does not conform to the schema gives `SchemaError::UnknownAction`, `Principal`,
`Resource` or `Context`, and a store `SchemaError::Entity` (with the UID of an entity that fails).
`Store::new` rejects two entities with the same UID with `SchemaError::DuplicateEntity`, and a request
or entities that cannot be laid out in the memory of the VM give `SchemaError::Layout(LayoutError)`. The
checks run in the kernel and return a boolean. When one rejects, the kernel checks are run again on the
parts of the input to report the part that fails. The error does not name the
attribute that fails.

`PolicySet::from_bytes` rejects a compiled policy set and a compiled schema compiled from different schemas (their
schema ids differ), and a compiled policy set with no schema id. The store loaders do not add the schema's action
entities, and a checked run reads every schema action from the compiled schema, as an entity with no
attributes or tags and the schema's ancestors. So building a store costs time in its own entities, not
in the number of actions. An action entity given in the store is checked and then read from the
compiled schema: it is rejected if it has attributes or tags, if a parent is not a schema ancestor of
the action, or if a schema ancestor of the action is neither a parent nor a schema ancestor of a
parent. The theorems of the checked path are stated of this run, on the given entities with the
ancestors of each action entity closed over the schema's action hierarchy and the missing schema
actions added (`../GUARANTEES.md` [ACTIONS]). The loaders accept the stores cedar-policy
accepts when it reads entities with a schema, and also those whose action parents are correct but
incomplete (`../docs/DESIGN.md` §4.1). A `Store` records the compiled
schema that checked it, and a set of another compiled schema rejects it
(`SchemaError::OtherCompiledSchema`).

The checks run in the kernel, on the packed values, and are proved sound.
`CedarxProofs.CheckedEndToEnd.end_to_end_checked` (`verif/`) has the conclusion of `end_to_end`, with
the checks in place of the hypothesis that the request and the entities conform to the schema, and
`end_to_end_checked_decision` has the conclusion of `end_to_end_decision` in the same way.

Two conditions outside the hypotheses of the theorems are the caller's: the `.cepa` and the `.cesc` come from a source you trust (the compiled policy set
carries no checksum of its bytes, and a corrupted instruction operand can change decisions), and the `.cesc`
was written by `cedarc --schema`. The details are in §2 of `../GUARANTEES.md`.

`MultiPolicySet` (`../docs/MULTI_POLICY_SET.md`) runs several full policy sets compiled for one schema on
one request and returns Cedar's response on their union, with global policy indices. It takes full programs
only: the deny of a decision program does not distinguish a satisfied forbid from no satisfied permit, so the decisions
of several sets do not give the decision of their union. A templated set has
`templates()` and `links()`; `policies()` lists the static policies, then the links
(`../docs/BYTECODE_DESIGN.md` §4.2 for the format, `../docs/DESIGN.md` §9 for templates). Links are changed
only by `cedarc relink`; the runtime then loads the new compiled policy set. A runtime reads the compiled policy sets of every
version from 1 to its own (`../docs/BYTECODE_DESIGN.md` §4.3).

### Features

- `cedar`: conversions from cedar-policy values. `Store::from_cedar` and `cedar::request_protobuf` encode
  the `Entities` or the `Request` with cedar-policy's `Protobuf::encode`, and the kernel's protobuf loaders
  read the bytes (`Store::from_protobuf`, `Session::is_authorized_protobuf`), so the theorems of those
  loaders apply and the encoder is trusted. `cedar::request`, `cedar::value` and `cedar::entity` convert to
  `cedarx` values with no protobuf and no theorem. The cedar-policy version is pinned (`=4.16.0`); a dependency on another 4.x
  release gets a second copy, and its values do not pass to `cedarx::cedar::*`.
- `slicing`, `overlay`: the experimental APIs below. `experimental` enables both.
- `internals`, `turbo`, `turbo-memo`: for the tests and benchmarks of cedarx itself; see "Benchmarks and
  internals". Without them the default API above is all there is.

## Experimental features

The slicing and overlay APIs may change in any release. They are off by default. The feature `experimental`
enables both, and `slicing` and `overlay` enable one each. Their theorems are stated in `../GUARANTEES.md`.

### Adding entities to a store per request (experimental)

Feature `overlay` (part of `experimental`). Add `features = ["overlay"]` or `features = ["experimental"]` to the dependency.

`is_authorized_with_entities`, `is_authorized_with_entities_into` and `decide_with_entities` (on `Session`)
authorize a request as if up to 16 given entities
were in the shared store, without rebuilding it. The API is experimental and may change. Added entities may
not have added entities as parents, and the overlay path rejects sets with templates. The call does not
modify the shared store and allocates nothing after warm-up; `../cedarx-integration/examples/overlay_cost.rs` times it against
rebuilding the store, and `../docs/ENTITY_OVERLAY_DESIGN.md` has the design, the theorems and the limits.
The theorems do not cover `MultiPolicySet`, `reload`, `evaluate` and `Memoized` with the overlay.

### Slicing a policy set to fixed principal, action or resource (experimental)

Feature `slicing` (part of `experimental`). Add `features = ["slicing"]` or `features = ["experimental"]` to the dependency.

`SlicedPolicySet::from_bytes(&schema, &artifact, &SliceWith::new().principal(uid), &SliceOptions::default())`
(`SliceOptions::optimize` applies the load-time rewrites) loads a compiled policy set of kind full keeping only the code that can run when the principal (and
the action, the resource, as given) is that UID. A policy whose scope is `principal == u` (or `action ==`,
`resource ==`) for another UID is dropped from memory, and so are its instructions; anything that is not
`==` in the scope is kept. `SlicedSession` runs requests on it. A request whose fixed variables differ from
the `SliceWith` is rejected with `AuthzError::InvalidForSlice`; there is no fallback. Policy indices in a
response are those of the sliced set; `original_index(i)` gives the position in the compiled policy set
(`policy_original(i)` returns both; `policy(i)` takes a position in the sliced set, unlike
`PolicySet::policy`). A set with templates is loaded unfiltered, with the same check. The API is
experimental and may change. `PolicySet::from_bytes` and the other existing paths are unchanged. The design,
the theorems and the limits are in `../docs/SLICING_DESIGN.md`.

`SliceWithHierarchy::new().principal(uid, ancestors)` (also `action`, `resource`) with
`SlicedPolicySet::from_bytes(&schema, &artifact, &hier.uids(), &SliceOptions { hierarchy: Some(hier), ..Default::default() })`
also removes the tests `principal in G`, `resource in G` and
`action in G`, with a single group or a set `[G1, G2]`, that are false for the fixed entity. `ancestors` is
the transitive closure of the entity (its ancestors, not its descendants). The caller states it, and every
request is checked against it: the request's store must hold the same ancestor set for the fixed entity,
otherwise the request is rejected with `AuthzError::InvalidHierarchyForSlice(var)`. The UID check runs first
and gives `InvalidForSlice`. An entity missing from the store has no ancestors, so it matches only an empty
closure. The check finds the entity in the store's index and looks up each pinned ancestor, so it costs
O(k log n) for k ancestors, once per fixed variable and request. `SliceWith` does not run it and keeps its
`in` tests. There is no conversion from `SliceWith`, because an empty list of ancestors states that the
entity has none. The tests that are
the only test of a policy (a value, not a branch) and `in` under `||` are kept.

The loaders keep nothing of the bytes of the compiled policy set. `from_bytes` copies its slice once for the decoder and drops
the copy after the decode; `from_vec(.., Vec<u8>)` (on the plain and the sliced sets) takes the `Vec` and does not copy. `report()`
returns a `SliceReport` with the policies kept and dropped and the instruction counts;
`SliceWith::report_dropped_ids()` also records the ids of the dropped policies.
`SlicedPolicySet::check_store(&store)` checks the pinned ancestors against a store without a request and
returns `InvalidHierarchyForSlice` as a request would. `principal_from_store(&store, uid)` (also
`action_from_store`, `resource_from_store`) builds the `SliceWithHierarchy` entry from `Store::ancestors`. A
slice error (`InvalidForSlice`, `InvalidHierarchyForSlice`) means the request was sent to the wrong set or the
store changed; it is not a property of the request.

A compiled policy set of kind decision is sliced by `SlicedDecisionSet::from_bytes(&schema, &artifact, &with, &options)` (and `from_vec`) and run with `SlicedDecisionSession::decide(&request)`.
The policy table is not filtered: `policies()` lists every policy of the compiled policy set, and `SliceReport::ops`
against `artifact_ops` shows what the program lost. A set with templates is not sliced.
`../docs/SLICING_DESIGN.md` §14 has the details and what the theorem `end_to_end_sliced_decision` states.

## Verification

```console
$ kernel/verus/verify.sh          # Verus: no panic, termination, verify ⇒ wf, when exec can fail
$ cd verif && lake build          # Lean: the translated kernel against Cedar's spec (end_to_end)
$ verif/scripts/extract.sh        # regenerate verif/CedarxKernel/{Types,Funs}.lean after editing kernel/
```

`verify.sh` needs a Z3 that runs on the host (`VERUS_Z3_PATH`, default the `z3` on `PATH`; the
Z3 bundled with Verus needs glibc 2.38 or newer). `extract.sh` needs Charon and Aeneas (on `PATH`, or `AENEAS_DIR`; the revision is the one `verif/lakefile.lean` pins). `scripts/verify_all.sh` at the
repository root runs the checks of this section and reports a checked-in translation that differs from the output of Aeneas; the
translation is checked in, so `lake build` needs neither tool. If `lake build` stops with `failed to read
file '….olean', incompatible header`, delete the `.lake/build` directory the message names
(`../README.md`, "Build and test"). The kernel is written in the subset of Rust both tools accept (see the
header of `kernel/src/lib.rs`). The top-level Lean theorems hold on a request and a store that conform to the
schema and are canonical, with closed entities (`../README.md`, "Proven guarantees"; `../GUARANTEES.md` A3):

- `CedarxProofs.EndToEnd.end_to_end` (`verif/CedarxProofs/EndToEnd.lean`): `is_authorized` on the program
  decoded from the bytes of the compiled policy set returns Cedar's response or runs out of memory; `end_to_end_decision` the
  same for `decide`; `end_to_end_t`, `end_to_end_decision_t` for a compiled policy set with templates. All hold for
  both load paths (`from_bytes`, `from_bytes_with` with `optimize`: the hypotheses `Fuse.LoadProg`,
  `LinksEnd.LoadLinks`).
- `CedarxProofs.CheckedEndToEnd.end_to_end_checked` and its variants: the same with the compiled schema's
  checks in place of conformance (`PolicySet`).
- `CedarxProofs.ProtoLoad.end_to_end_proto` and its variants: the same with the store loaded by
  `proto::load_entities` (`Store::from_protobuf`) from the bytes `Cedarx.Proto.entities` decodes. The parsers
  of the extension strings are those of `cedar-common-kernel` (`../cedar-common`), proved equal to Cedar's
  (`ext_agree`); the main crate's loaders and `cedar::value` call the same ones.
- `CedarxProofs.ProtoLoad.end_to_end_proto_checked_preq` and `CedarxProofs.CheckedEndToEnd.end_to_end_checked_preq`
  and their variants: the same with the request loaded by `proto::load_request`
  (`Session::is_authorized_protobuf`) from the bytes `Cedarx.Proto.request` decodes
  (`ProtoRequest.load_request_correct`, `load_request_canonical`).

The code of this crate outside `kernel/` is not translated and is trusted: the conversions appear as the
`MainCrate*` hypotheses, and `PolicySet::load` (the kind check, the choice of program and links) is linked to
`LoadProg` and `LoadLinks` by its docstring and that of `end_to_end`; building `Response` from the kernel's
lists is not covered. `../GUARANTEES.md` lists the gaps, `../docs/DESIGN.md` §3.5 what is trusted, and
`../docs/BYTECODE_DESIGN.md` §7.4 the content of each proof file.

## Benchmarks and internals

This section is for work on cedarx itself: the benchmarks, the tests that compare it with cedar-policy and
the Lean specification, and the non-default features that expose or replace internals. A user of the
checked API does not need it.

### The `internals` feature

The non-default `internals` feature exposes the unchecked path and the low-level items, `#[doc(hidden)]`, for
benchmarking and external testing: `UncheckedPolicySet`, `UncheckedSession`, `UncheckedStore`,
`UncheckedMultiPolicySet`, `UncheckedMultiSession`, `Vm`, `Op`, `Cell`, `Program`, `LoadedRequest`,
`Outcome`, `PolicyResult`, `Var`, `PatElem`, `EntityLoadError`, `pub mod arena`, the `PolicySet::new`
method and `CompiledSchema::check_store`, `PolicySet::is_authorized_loaded_unchecked` and
`decide_loaded_unchecked` (authorization alone, for benchmarks), `evaluate` on the unchecked sets, and the helpers of
the `cedar` feature (`cedar::store`, `cedar::store_direct`, `cedar::loaded_request`). The unchecked types assume that the request and the entities conform
to the schema the policies were compiled with, assumption A1 of the theorems (`../GUARANTEES.md` §2). The methods of the default types that take `Vm`, `LoadedRequest` or `UncheckedStore` as arguments
(`PolicySet::is_authorized_loaded`, `decide_loaded` and `CompiledSchema::check_loaded`,
`check_store`) exist only with this feature; `Session` and the one-request `PolicySet::is_authorized` and
`decide` are the checked entry points.

### The `turbo` and `turbo-memo` features

The non-default `turbo` feature makes `UncheckedStore` (and `Hinted`) call the entity index lookups of
`cedarx_kernel::turbo::index` in place of the kernel's (`SortedIndex::find`, `entity_hint`, `anc_find`). Each
has in Verus the same functional contract as the kernel function it replaces, and both are verified against
it (`kernel/verus/verify.sh` runs a second time with the feature), so they return the same value on every
input. The Lean theorems cover the kernel functions, not these: with `turbo` they hold of the default build,
and the link to the optimized lookups is the two Verus proofs (`../docs/BYTECODE_DESIGN.md` §7.6). The
feature adds no trusted model of the standard library (`kernel/src/turbo/std_models.rs` contains no model). Build with
`cargo build --release --features turbo`, or, in `../cedarx-integration`, `--features turbo` for the tests and the
examples.

The `turbo-memo` feature (it includes `turbo`) also makes the authorization functions (`is_authorized`,
`decide` and the multi-set ones) look entities up through `Memoized`, the per-run memos of
`cedarx_kernel::turbo::memo` kept in the `Vm`: entity and ancestor lookups by address, and the principal's
and the resource's entity on first use. The memos are used where an estimate predicts that they save time:

- on a store of fewer than `HINTED_MIN` (48) entities and a set whose runs are expected to hit the memos at
  least `MEMO_MIN_HITS` (1) times. The expectation is computed once per set, by the first run on a small
  store, not at load (`src/memo_gate.rs`): the lookups of the principal's and the resource's entity in the
  program, minus the distinct targets, averaged over the sections of the action table;
- on a store of 48 to 256 entities (up to `cedarx_kernel::index::LARGE`), for a set without templates, for
  its first 64 runs, which count the lookups served by a slot (`Memo::hits`). The set keeps the memos if
  those runs averaged 3 or more hits (`MemoProbe`), and goes back to `Hinted` otherwise;
- not above 256 entities: the kernel resolves the principal and the resource once per run there, and the
  memos cost a slot hit at each site, and ancestor tests against a literal never reach them.

The memo functions have in Verus the contract "return what the lookup returns on the key bytes", plus an
invariant on the epoch and the slots, and they hold only addresses of the store and request segments; the
main-crate code in `src/store.rs` that calls them is trusted. The module is verified with `turbo`, so the Verus proof
does not depend on `turbo-memo`. The feature is separate because the memo does not save time in every case: a hit
saves a search on a small store, a run with no hit costs a little more than the plain one, and sets with
templates and links lose with it whatever they look up. `../docs/DESIGN.md` §6.4 has the table of the three
builds. `../cedarx-integration/tests/turbo_gate.rs` checks the estimate on some fixtures and that forcing the memos on or off gives
the same responses.

### Test and benchmark

```console
$ cargo test --release --features cedar,internals,experimental,turbo-memo   # the tests of cedarx alone: api, ext_parsers, turbo_readers, turbo_memo
$ cd ../cedarx-integration
$ cargo test --release --features experimental,turbo-memo   # needs cedarx-spec, cedarx-proto-check and cedarx-template-check
$ RANDOM_STORES=3000 cargo test --release --features experimental --test random
$ cargo run --release --example bench
$ cargo run -q --release --example walkthrough -- ../demo/example ../demo/out
```

The tests and examples that need `cedarc` (the compiler) are in `../cedarx-integration`, which depends on
`cedarc` and `cedarx` and calls the `cedarc` library; `cedarx` does not depend on `cedarc`. Its tests of the
command line (`cli_diff`, `formats`) run the `cedarc` binary: build it first with `cargo build --release` in
`../cedarc`. With the default features the tests of `cedarx` itself are skipped, since each needs `internals`
or `turbo`. The suites
and the examples are described in `../docs/DESIGN.md` §5. `scripts/bench_table.py`, `bench_batch.py`,
`bench_relink.py`, `memory_table.py` and `turbo_table.py` regenerate the tables of `../docs/DESIGN.md` §6 and
write the rows to `../docs/figures`; `bench_chart.py`, `memory_chart.py` and `turbo_chart.py` redraw the
charts from them.

