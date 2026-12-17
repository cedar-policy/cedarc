# cedarx-integration

Tests, examples and benchmarks that need both `cedarc` (the compiler) and `cedarx` (the runtime).
The crate depends on both; neither depends on it, and `cedarx` does not depend on `cedarc`.

- `src/lib.rs`: `compile_bytes`, `compile_schema_bytes`, `compile`, `relink_bytes`, `relink` and the
  unchecked variants. They call the `cedarc` library in process (`cedarc::compile`,
  `cedarc::compile_schema_from`, `cedarc::relink`) and load the result with `cedarx`. `compile_bytes`
  hashes the protobuf encoding of the policy set with `cedarc::input_hash` and passes the hash to
  `cedarc::compile`.
- `src/fixture.rs`: the fixtures (`benches/`, the use cases of cedar-examples, the cedar-benchmarking
  corpus), the generated requests and links, and the paths of the Lean executables.
- `src/cli.rs`: `cedarc` as a process, for the benchmark that times the command line
  (`examples/relink.rs`).
- `tests/`: differential tests of `cedarx` against cedar-policy and the Lean `cedarx-spec`, and of
  `cedarc` against the Lean `cedarc` and `cedarc-dump`. `cli_diff` and `formats` run the `cedarc`
  binary (`cargo build --release` in `../cedarc`, or `$CEDARC`).
- `examples/`: the benchmarks of `../docs/DESIGN.md` §6 and the walkthrough of the top-level README (`../README.md`).

```console
$ cargo test --release --features experimental,turbo-memo   # needs the Lean executables of ../spec
$ cargo run --release --example bench
```

`turbo`, `turbo-memo`, `slicing`, `overlay` and `experimental` select the features of `cedarx`;
`cedar` and `internals` are always on. `examples/memory.rs`, `prof.rs`, `counters.rs` and
`slice_bench.rs` use Linux-only `libc` calls and do not build on macOS. `../docs/DESIGN.md` §5
describes the tests.
