# Demo: compile a Cedar policy set with cedarc, run it on cedarx and cedarx-spec

The demo compiles a Cedar policy set with `cedarc` and runs the result on both
runtimes with the requests of `example/requests.json`:

- cedarx, the Rust runtime (`../cedarx`), checked against `cedar-policy`'s
  authorizer;
- cedarx-spec, the Lean runtime (`../spec/CedarxSpec/Exec/VM.lean`), checked
  against the Cedar Lean spec's `isAuthorized`.

Both run the compiled policy sets `cedarc` writes (`.cepa`, the format of
`../spec/CedarxSpec/Exec/Wire.lean`): the policy set compiled to the full
program (`cedarc --full`, `out/full.cepa`) and to the decision program
(`cedarc --decision`, `out/decision.cepa`; `compilePolicySet`,
`../docs/COMPILER_DESIGN.md` §1.1, §7 and §8). `cedarx-spec` decodes the same bytes
(`../spec/Cli/Decode.lean`) and checks that encoding the decoded set gives the
file back.

```console
$ ./demo.sh build      # cargo build cedarc and the Rust driver (once)
$ ./demo.sh build lean # also lake build cedarx-spec, for the `lean` step
$ ./demo.sh all        # compile, show, rust, and lean if cedarx-spec is built
```

`./demo.sh <step>` runs one step at a time.

`./demo.sh tui [large-dir]` is the interactive version, for a talk. It needs a terminal of
at least 160 columns by 50 rows, and `./demo.sh build`; it does not use cedarx-spec. It has seven pages:

1. Title: the logo, "A compiler and runtime for Cedar policies" and the repository URL.
2. Inputs: `example/`'s policies, schema, entities and requests.
3. Compile: one `cedarc` call per Enter, with its time and output size: `cedarc --schema` alone,
   then with `--policies`, for the full and the decision program, on the policy and schema text.
4. The compiled schema (`.cesc`): the first bytes, then the same bytes decoded.
5. The compiled programs (`.cepa`), disassembled next to the policies. `d` switches between the
   full and the decision program, `Tab` between scrolling the policies and the program.
   `J`/`K` select an instruction and `f` flashes the targets of its jump (a click on the
   instruction does the same).
6. Authorization of the requests, cedarx against cedar-policy, both validating.
7. The race: both engines load `large-dir` (default `../benches/doc_sharing`; any directory
   with `policy.cedar`, `schema.cedarschema` and `entities.json`) and authorize requests on their
   own cores for 6 s, with the requests done and the live heap of each engine on one chart.
   Then a slow-motion replay of the first 100 ms (`space` pause, `+`/`-` speed, `[`/`]` window,
   `l` log or linear, `0` restart, `R` run again).

The heap numbers come from a counting allocator in the demo binary, which charges each
allocation to the engine's thread, so it is the live heap and not the resident set. The
allocator adds a few ns to each allocation, which costs cedar-policy more than cedarx.
The compiled files go to `out/tui`. `q` quits. The mouse is captured while it runs, so
selecting text in the terminal needs Shift.

| step | command it runs | what it shows |
|---|---|---|
| `compile` | `demo encode example out`, then `cedarc --schema example/schema.cedarschema --policies out/policies.pb out/full.cepa` and the same with `--decision` to `out/decision.cepa` | the policy text, the compiler calls and their times, the compiled policy set sizes |
| `show` | `xxd out/full.cepa`, `demo dump` on both compiled policy sets | the raw bytes; the policy table and the bytecode of each program, a blank line before each `trybeg` |
| `rust` | `demo run out/full.cepa example` | decision and determining policies per request, cedarx vs `cedar-policy`, and ns per request for each |
| `lean` | `cedarx-spec` on each compiled policy set and `out/requests/*.pb` | the size of the program; per request, the decision and the determining policies (full program) or the decision (decision program), cedarx-spec vs the Lean spec, and ns per request |

`ITERS=N ./demo.sh rust` (or `lean`) sets the number of timed runs per request
(default 10000). A row that does not agree with its reference, or with the `expect`
of `requests.json`, ends in `MISMATCH`, and the command exits with status 2.

## The files

- `example/`: a photo-sharing policy set with 3 permits, 2 forbids and the
  template `shared-view`, covering `in` on a group and on nested albums,
  attributes, `contains`, `unless` and `isInRange`. The template has no link
  here, so it decides no request; the walkthrough of `../README.md` links it.
  `entities.json` does not list the actions `view` and `edit`: cedar-policy
  adds them when it reads the entities with the schema, and the checked runs
  of cedarx read them from the compiled schema. The demo driver uses
  `UncheckedPolicySet` and `UncheckedStore`, behind cedarx's `internals` feature. `requests.json`
  holds 8 requests with their expected decision.
  Any directory with the same four files can be passed: `./demo.sh all path/to/dir`.
- `rust/`: the driver `demo`, on the `cedarx` crate.
  - `encode` writes `out/policies.pb` (the protobuf `PolicySet` that `cedarc`
    reads, with the policies and templates, each named by its `@id`) and
    `out/requests/NN-<name>.pb` (one `AuthorizationRequest`
    per request, for `cedarx-spec`).
  - `dump` loads the compiled policy set with the Rust loader, which decodes and verifies it,
    and prints it with the `PInstr` mnemonics.
  - `run` runs the requests on cedarx.
  - `tui` is the interactive demo (`src/tui.rs`); `src/race.rs` is the race of its last page.
- `cedarc` is the Rust compiler, `../cedarc/target/release/cedarc`
  (`../cedarc/src/main.rs`), which writes the bytes of the Lean `cedarc`
  (`../spec/Cli/Cedarc.lean`). `cedarx-spec` is the executable of `../spec`
  (`Cli/CedarxSpec.lean`); it decodes the compiled policy set (`Cli/Decode.lean`,
  not proved) and runs each request with `isAuthorizedP` (full program) or
  `decideP` (decision program).

## Measured quantities

- `rust ns`: `UncheckedPolicySet::is_authorized` on a request packed beforehand: the
  full program, as cedarx-spec runs it.
- `cedar ns`: `cedar_policy::Authorizer::is_authorized`.
- `lean ns`: `isAuthorizedP` on the full program: the response has the
  determining and erroring policies; or `decideP` on the decision program. It
  erases the request variables into the arena on every use. `cedarx-spec`
  compares the whole response (full) or the decision (decision) with
  `Cedar.Spec.isAuthorized`.

The `rust ns` and `lean ns` of the compiled policy set of kind full run the same full program and
compute the whole response. See
`../cedarx-integration/examples/bench.rs` and `../docs/DESIGN.md` §6 for numbers on more
fixtures.
