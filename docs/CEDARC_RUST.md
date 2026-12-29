# cedarc in Rust

`cedarc` is the compiler from a Cedar policy set and schema to the compiled policy set (`.cepa`)
and the compiled schema (`.cesc`). It has two implementations. The Lean one (`spec/CedarcSpec/Exec`, with
the executable `spec/Cli/Cedarc.lean`) is the specification: the compiler's theorems
(`spec/CedarcSpec/Thm`) are about its functions, and [`COMPILER_DESIGN.md`](COMPILER_DESIGN.md)
describes it. The Rust one (`cedarc/`) is the `cedarc` executable the tools run, and its kernel is
proved to compute what the Lean functions compute. This document describes the Rust
implementation and what is proved about it.

## 1. How the Rust kernel stays proved

The structure follows the Rust VM ([`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §6.7, §7.4).

<a id="def-relation"></a>
**Definition 1 (Relation).** A *relation* ties a Rust value, as Aeneas translates it, to the Lean value
it stands for. There is one for each type that crosses a function boundary: `RTInput`, `RSchema`,
`RMetadata`, `RLink`, `RCompiledSchema`, `RBytes` (bytes to a `ByteArray`), `RStr` (bytes to a `String`,
`RStr v s : v = s.toUTF8`), and so on, in `cedarc/verif/CedarcProofs/Rel.lean` and the files named for
each pass.

- The **kernel** (`cedarc/kernel`, crate `cedarc-kernel`, a [kernel](DESIGN.md#def-kernel)) is the
  compiler's functional code, written in the subset of Rust that Charon and Aeneas accept. Aeneas
  translates it to Lean functions over Aeneas's types (`alloc.vec.Vec`, `Std.U8`, `Result`) in
  `cedarc/verif/CedarcKernel/{Types,Funs}.lean`.
- A [**refinement theorem**](DESIGN.md#def-refinement) for each ported function states: if the translated
  function returns `ok y` on inputs related to the Lean inputs, then `y` is related to what the Lean
  function returns.
- Composing the refinement theorems of the passes gives `rust_cedarc_policy_set_encoded`,
  `rust_cedarc_policy_set_encoded_c`, `rust_cedarc_schema` and `rust_cedarc_relink`
  (`cedarc/verif/CedarcProofs/RustCompilerSoundness.lean`). Each holds for any hash `H`: if the
  inputs are related and the Rust function of the mode returns bytes, they are the bytes of the Lean
  function of that mode. The hypothesis "the Rust function returns bytes" has one definition per
  mode (`RustCompilePolicySet`, `RustCompileSchema`, `RustRelink`): both kernel stages return `ok`,
  and the digest that the main crate passes to the second stage is `H` of the bytes that the first
  stage returned. The Lean functions are `compilePolicySetEncodedH` (`--policies` with
  `--schema`), `compilePolicySetEncodedHC` (`--policies` with `--trusted-cesc`), `tablesOf`
  followed by `compileSchemaEncoded` (`--schema`), and `compileRelink` (`cedarc relink`). With `H`
  the SHA-256 of `Cli.Sha256.hash` they are the bytes that the Lean `cedarc` writes.
- `rust_cedarc_accepted`, `rust_cedarc_authorization`, `rust_cedarc_decision` and
  `rust_cedarc_accepted_compiles` restate `compilesT_accepted`, `authorization_correct_t`,
  `decision_correct_t` and `acceptedT_compiles` of the Rust output, with the same hypotheses.
- The converse of each refinement theorem, completeness, is stated in `GUARANTEES.md` §1 and A7;
  its lemmas are in the directories `Total/`, `Complete/` and `Size/` of
  `cedarc/verif/CedarcProofs`, and the theorems in the files `Total*.lean` and `Complete*.lean`
  at its root. The composition with the cedarx kernel is in the package `verif/`
  (`GUARANTEES.md` [E2E-CEDARC]).

## 2. Layout

- `cedarc/kernel`: the verified kernel. One module per pass of the Lean compiler: `types.rs`,
  `typing.rs`, `walk.rs`, `comb*.rs`, `lub.rs`, `lookup.rs`, `caps.rs`, `canon.rs`, `wellformed.rs`,
  `validate.rs`, `subst.rs`, `policy.rs` (typing); `normalize.rs`, `restrict.rs`, `tree.rs`, `full_path.rs`,
  `decision_path.rs`, `rewrite.rs`, `steps.rs`, `schedule.rs`, `structure.rs`, `simplify.rs`, `cost.rs`, `action_holds.rs`
  (the passes of `COMPILER_PASSES.md`); `compiler.rs`, `assemble.rs`, `load.rs`, `prog.rs`
  (expression compiler, assembler, packing); `authorizer.rs` (the two stages of each mode);
  `wire.rs`, `arena.rs`, `bytecode.rs` (encoder);
  `template.rs`, `tinput.rs`, `relink.rs`, `read.rs` (templates and relinking); `schema_check.rs`,
  `schema_tables.rs`, `schema_decode.rs`, `schema_decompile.rs` (compiled schema). The extension
  parsers are in `cedar-common-kernel`, shared with cedarx. `ir.rs`, `irhelp.rs`, `clone.rs`, `eq.rs`,
  `sort.rs` and `err.rs` hold the IR, its helpers, the clones and equalities of the kernel types, the
  merge sort and the error codes.
- `cedarc/verif`: the Lake package with the Aeneas translation, the relations and the refinement
  theorems. It requires `spec/` and `cedar-common/verif`, not `cedarx/verif`. The package `verif/`
  requires both `cedarc/verif` and `cedarx/verif`, and holds the composed theorems.
- `cedarc/`: the [main crate](DESIGN.md#def-main-crate) and the command-line tool (`src/`): reading the
  input (`input.rs`, `convert.rs`), the metadata, the SHA-256, the limits check, the messages of the
  kernel's error codes (`error.rs`) and the command line (`main.rs`). It is trusted. The library entry points are
  `compile_policy_set_encoded`, `compile_schema` and `relink`.
- `cedarc/tests`: `dump.rs` and `input.rs`. The differential tests against the Lean `cedarc` are in
  `cedarx-integration/tests` ([`DESIGN.md`](DESIGN.md) §5).

The Rust compiler takes the protobuf `ValidationRequest` and cedar-policy's AST (policies and
schema in Cedar text, JSON or protobuf), both through cedar-policy-core types, converted into the
kernel's types in the main crate, outside the kernel. The Lean `cedarc` reads only the
`ValidationRequest`.

## 3. What stays trusted

- **The input.** `Cli/Cedarc.lean` reads a protobuf `ValidationRequest` (`CedarProto`,
  `Cli/Decode.lean`) into `Policies`, `Schema` and `TInput`. In Rust, the main crate decodes the same
  protobuf (cedar-policy's `decode_unchecked`) or takes cedar-policy's AST, and converts it into the
  kernel's types (`convert.rs`, `input.rs`). The theorems take the converted inputs as the
  hypotheses `RTInput` and `RSchema`.
- **The hash.** `compilePolicySetEncodedH` takes the hash `H` as a function; the kernel has no closures. The
  kernel computes `Wire.linksDigestInput cps`, the main crate hashes it with the `sha2` crate, and the
  kernel encodes with the digest. The theorems quantify over `H` and assume that the digest the
  main crate passes is `H` of the bytes the kernel returned. The same split serves `compileRelink` and the
  schema id. The library function `compile` takes the input hash from the caller; the command line hashes
  the bytes of the policies file.
- **Error messages.** The Lean compiler returns `Except String`. The kernel returns an error code
  with the data the message needs, and the main crate formats it. The refinement theorems relate `ok` to
  `ok` only, so the message text is not part of them.
- **The metadata.** The main crate builds it (`RMetadata`), with the schema id `SHA-256(Schema.tablesOf
  schema)`.
- **The limits check.** Before writing, the main crate runs `cedarc::check_limits`, which decodes the compiled policy set with the kernel's decoder (`cedarx_kernel::decode_policy_set`) and makes the UTF-8 and kind checks of cedarx's loader.
- **Library models.** `cedarc/verif/CedarcKernel/TypesExternal.lean` defines `Rc T` as `T`, and
  `CedarcKernel/FunsExternal.lean` defines `Rc::new`, `Rc::clone` and the `Deref` of `Rc` as `ok` of their
  argument, and `Vec::append v other` as `ok (v ++ other, [])`, a failure when the length would pass
  `Usize.max` (Rust panics on a capacity overflow). The kernel shares through `Rc` the environments'
  `ets` and `acts`, the `Slim` of a typed annotation, record types, the context of each action, each
  request type, the identifier and path of a `Name`, the `eid` of a `Uid`, the string of a `Prim::Str`,
  and the policy and typing of a dispatch-tree item. It never mutates
  through an `Rc`: `cedarc/kernel/src` has no `Rc::get_mut`, `Rc::make_mut` or interior mutability.
  These models are trusted like Aeneas's own models of `Vec` and the integers (`GUARANTEES.md` G3).
- **Tools.** Charon, Aeneas, Verus and Z3.

**Totality and completeness.** The files `Total*.lean` and `Total/*.lean` prove the converse of `rust_cedarc_schema`
(`rust_cedarc_schema_total`, `rust_tables_of_total`), of `rust_cedarc_relink`
(`compile_relink_total`), and of single functions below `compilePolicySetEncodedH`, each of the
form "if the Lean counterpart returns, the kernel function returns `ok`" under a bound on the
lengths of its arguments. `compile_relink_total` is split in two stages because the main crate
hashes the digest input between the calls ("The hash" above). The files `Complete*.lean` prove,
for each part of the policy compile path and for `decompile_schema`, that the kernel function
returns `ok (.Ok _)` on inputs related to Lean inputs on which the Lean function succeeds, under a
bound on a measure of the Lean inputs; the relation of the results comes from the soundness lemma
of the same function. They are grouped in the directories `Complete/Full/` (the full path),
`Complete/Decision/` (the decision path), `Complete/Templates/` (templates and the link types
section) and `Complete/Encoder/` (the expression compiler, the assembler and the writer), and in
the files `RustCompilerCompletenessSchema*.lean` and `CompleteDecompile.lean`; the files of `Size/`
bound the measures by measures of the input. `Size/InputSize.lean` bounds the atoms of these
measures by the size of the input (`GUARANTEES.md` §5), `Size/CompileN.lean` bounds the measure of
the compile stages below `2^63` within the limits on the input and the size of the output, and
`Complete/Encoder/LeanLower.lean` bounds the arenas, the links and the link types section by the
size of the output; with them, `RustCompilerCompleteness.lean` proves the completeness of
`cedarc --policies` from the bytes of the Lean compiler with no size hypothesis.
`GUARANTEES.md` §1 states the hypotheses of the top-level theorems, and the measures are defined
in their docstrings (`GUARANTEES.md` G24 names the files).

The relation between a kernel error code and the Lean message is not proved.
`spec/CedarcSpec/Exec/Checked.lean` (`addActions`, `checkStore`, `isAuthorizedChecked`) is not
ported, since no path from the compiler entry points reaches it; its Rust counterpart is
`cedarx/kernel/src/schema.rs`, proved in `cedarx/verif/CedarxProofs/CorrectOnBytesChecked.lean`.

## 4. How the Lean code maps to Rust

The proofs follow the Lean definitions, and the kernel's shape follows what Aeneas accepts.

| Lean construct | Rust form |
|---|---|
| well-founded recursion with a lexicographic measure (`Exec/Compiler.lean`, `Simplify.lean`, `Assemble.lean`, `IR.lean`) | Rust recursion; the refinement is proved by the same induction as the Lean definition, and Verus proves termination with the same measures (§5) |
| `StateT` over `Except` (`compileOne`) | the state `St` is passed by value and returned, the shape of `StateT σ M α = σ → M (α × σ)` |
| `List.mergeSort` (`sortByCost`, `canonTbl`) | one generic function, a literal port of core Lean's `List.mergeSort` (`splitInTwo` and `merge`), with the comparator as the trait `sort::Le<T>` (`le` and `dup`; the Aeneas model of `Vec` has no `pop`), so no stability argument is needed |
| `Map.make` (record literals) | `insertCanonical` and `canonicalize` on UTF-8 bytes (`canon.rs`); the one lemma needed is that `<` on `String` is lexicographic `<` on `toUTF8` (`string_lt_iff`) |
| `Std.HashMap` in `SchemaCheck.intern` | the kernel keeps buckets of node indices (`Tbl.buckets`, hashed by `node_hash`, FNV-1a over the tag and fields), and `lookup` takes the largest index of an equal node in the bucket. The proofs use only that `node_hash` is a function: the invariant is `t.idx[n]? = lastIndexOf t.nodes n` |
| `ByteArray` writers | `Vec<u8>` pushes; the relation is equality of the bytes |
| `Nat` arithmetic | `usize` and `u32`, with the bounds the encoder checks (`add_nat` returns `Overflow` exactly when the sum is above `usize::MAX`) |
| `String` building for errors | error codes (§3) |
| the extension parsers of `typeOfConstructor` | `cedar-common-kernel`, each parser proved equal to Cedar's |
| `leftPath m` and `cands` (subtypes `{ s // s ∈ leftPath m }`) | Aeneas stops with "Internal error" on a loop over a `Vec<&MTypedExpr>`, so the kernel has `left_path_len m` and `left_at m k`, and `cands` returns indices in `leftPath m` |
| a hash passed as a function `H` | the kernel returns the digest input and the main crate hashes it (§3) |
| the fixed sequences of optimization passes (`Exec/Steps.lean`, `OptPasses.lean`) | plain functions in `steps.rs`, one call per step in the order of the Lean list, each of type `(envs, x) -> Result<x, CompileErr>` (the level 4 step `drop_nop_jumps_step` takes the entity schema in place of `envs`, since the level has no context); no `Vec<StepId>`, enum or `dyn`. A Lean `seen` list is a `Vec` that is only queried by membership (`SeenRel`). The refinement of a sequence is `Refines.seq` over the theorems of its steps (`CedarcProofs/Steps.lean`); [`COMPILER_PASSES.md`](COMPILER_PASSES.md) §5.3 describes the parts of a step |
| `IR.asm` returning an error in `blockCost` | `block_cost` returns the `Err`, and `sort_by_cost` pairs each item with its cost once, sorts the pairs and drops the costs |

Other consequences of the Aeneas subset on the code:

- A fallible loop is its own function: Aeneas stops with "Early returns inside of loops are not
  supported yet" on a loop with a `return` inside a `match` arm, and with "Internal error" on a loop
  whose body binds a shared borrow returned by a function (`opt_strs_body`, `strs_body`,
  `encode_instrs`, `first_entry`, `is_uid_entry`).
- A Rust variable named like a kernel module (`arena`) hides that module's namespace in
  `Funs.lean`; the parameter of `encode_program` is `a`.
- Definitions of `CedarcSpec/Exec/Compiler.lean` that the refinement theorems name are `public`:
  the files of `cedarc/verif` are not modules and see only the public part of a module.
- Rust values that stand for Cedar sets and maps are related element by element in list order, and
  strings are UTF-8 bytes (`RStr v s : v = s.toUTF8`); equality of byte strings decides equality of
  strings by injectivity of `toUTF8`.

## 5. Proofs about termination

Verus proves, for every function and loop of the kernel, that it terminates
(`cedarc/kernel/verus/verify.sh`; the count is in [`DESIGN.md`](DESIGN.md) §3.6), and the kernel contains
no `exec_allows_no_decreases_clause`, `external_body`, `assume` or `admit`. The measures:

- the tree argument (`Expr`, `MTypedExpr`, `CedarType`, `Tree`, `Code` and their `Vec`s): a `Box` child
  decreases with no hint; in a loop over a `Vec`, `assert(decreases_to!(xs => xs[i]))` (or
  `xs[i].1`) comes before the call;
- a tree, a rank and a counter for the expression compiler (`cond_at` `m, 4, 0` down to
  `compile_node_acc` `m, 0, 0`; `bind_then_acc` `m, 1, cs.len() - j`), the measures of `Compiler.lean`, and
  a tree and a rank for `wellformed.rs`;
- a spec size and a rank where a function takes two sibling subtrees (`cost_plus2`, `occ_e2`,
  `check_entities2`, the `asm_*` cases) or recurses on a copy (`atype_all` on `clone_expr(&xs[j])`):
  `expr_size`, `exprs_size`, `rec_size` (end of `types.rs`) and `code_size` (end of `ir.rs`);
- `clone_expr`, `clone_exprs` and `clone_attr_exprs` preserve the size, and `left_child_e`,
  `left_child` and `left_at` return a subtree of their argument (`decreases_to!`).

The Verus annotations are `cfg_attr(verus_keep_ghost, …)` attributes, `proof!` blocks and
`#[cfg(verus_keep_ghost)]` items, which Charon does not see.

In Lean the translations of the recursive functions and loops of `CedarcKernel/Funs.lean` are
`partial_fixpoint`s (576 of them), so a refinement theorem starts from a Rust `ok`. That a
translation does not diverge follows from the Verus proof only through Charon and Aeneas, which are
trusted. The totality and completeness theorems of §3 state it in Lean for the functions that the
entry points call, on the inputs that satisfy their hypotheses; the bounds exist because
`Vec.push` fails at `Usize.max` in Aeneas. `GUARANTEES.md` G7 lists the functions of which a
theorem states that they return `ok`.

## 6. Compile time and memory

The Rust `cedarc` is the release build of `cedarc/` (`[profile.release]`: `lto = "fat"`,
`codegen-units = 1`, `debug = 1`, which adds line tables only), with jemalloc as the global allocator
of the tool and of the benchmarks of `examples/`. `docs/figures/bench-rows.json` has the `compile_ms`
of each case (`cedarc --full` as a process), and `DESIGN.md` §6.3 the memory of validation and
compilation.

The Lean compiler shares the values that a straight Rust port copies (strings, types, expressions,
environments, items, instructions). The kernel avoids these copies, each without changing what a Lean
function computes, so the theorem statements of `cedarc/verif` do not depend on them:

- `clone_bytes` reserves its capacity and extends from the slice, instead of pushing one byte at a
  time.
- `schema_wf` checks the entity and action schema once and then each request type, since only the
  request type depends on the environment. Cedar's `Schema.validateWellFormed` checks the whole schema
  once per environment. The lemmas take the environment's `ets` and `acts` (`REnvS`), so one kernel
  environment relates to every Lean one.
- Annotations, record types, the context, the request type, the names, `eid`s and strings of `Name`,
  `Uid` and `Prim::Str`, and the items of the dispatch tree are shared through `Rc` (§3), and the
  per-environment loops take their children's results by value and are allocated with
  `Vec::with_capacity` (in the Aeneas model `with_capacity` is `Vec::new`, so the capacity is not
  part of any statement). `type_policies` runs the class walk (`atype_all_c`, `classes.rs`,
  `walk_c.rs`), whose loops have the same shape: the kernel types each class once and expands the
  result to the environments of the class.
- Instruction lists are built into an accumulator passed by value (`asm_x_acc`, `asm_head_acc`: the
  result is `out` followed by the code of `asmX` from that index), with forward jumps pushed as
  placeholders and set (`set_instr`) once the target is known, and `push_instrs` appends by moving
  (`Vec::append`). The functions that have guarded theorems are wrappers that call the `_acc` ones.
- `intern` uses the bucket index of §4, which makes building the tables linear in the number of nodes.
- `mayHold` is decided once per action: with `Some(&schema.acts)`, `action_key` tests `has_action`
  once per action and `action_holds` once per item, since every environment of
  `environments(schema)` has the schema's actions.
- The CSE of `compile_at_acc` compares, looks up and counts on the `MTypedExpr` (`mexpr_eq`,
  `expr_mexpr_eq` for the context, `occ_ge2`, which stops at the second occurrence), and builds
  `untyped(m)` only when something is shared. The shared expressions of the context are
  `Rc<Expr>`, so `shift`, `bind_ctx` and `clone_sctx` copy pointers.
- `dispatch_in`, `type_chain` and `uid_chain` take their vector by value and move each child `Code`
  out (`take_code_in`, as `seqs` does with `take_code`), so lowering a tree copies no subtree. A
  `Code::Expr` or `Code::Guard` holds `Rc<MTypedExpr>`: the block of an item that needs no handler
  shares `Item.typing`, and `peel` copies the conjuncts it splits off.
- Each template is typed twice and not four times: `template_info_live` types the trueified template
  once and returns its `TemplateInfo` and its live environments.

The decision path assembles each item twice: `block_cost` assembles `decision_block(it)` to count
its instructions, and the program assembles the block again at its final offset with the final
literal table, so the two results cannot be shared. The block of a safe item shares the typing, so
neither assembly copies it.
