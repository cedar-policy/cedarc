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
  function returns. It is an ordinary Lean proof about the translated code.
- Composing the refinement theorems of the passes gives `rust_cedarc_policy_set_encoded`,
  `rust_cedarc_policy_set_encoded_c`, `rust_cedarc_schema` and `rust_cedarc_relink`
  (`cedarc/verif/CedarcProofs/EndToEnd.lean`; `rust_cedarc_decompile` is in `SchemaDecompile.lean`). Each
  holds for any hash `H`: if the inputs are related and the Rust function of the mode returns bytes with
  the hash `H`, then they are the bytes of the Lean function of that mode. We state "the Rust function
  returns bytes" as one hypothesis `hr`, with one definition for each mode (`RustCompilePolicySet`,
  `RustCompileSchema`, `RustRelink`): both kernel stages return `ok`, and the digest that the main
  crate passes to the second stage is `H` of the bytes that the first stage returned. The Lean functions
  are `compilePolicySetEncodedH` (`--policies` with
  `--schema`), `compilePolicySetEncodedHC` (`--policies` with `--trusted-cesc`), `tablesOf` followed by
  `compileSchemaEncoded` (the compiled schema), and `compileRelink` (`cedarc relink`). With `H` the SHA-256 (`Cli.Sha256.hash`) they are the
  bytes the Lean `cedarc` writes, so every theorem stated over those bytes holds of the Rust output
  whenever the Rust tool returns one.
- `compilePolicySetEncodedHC_eq` gives `compilePolicySetEncodedHC` as `compilePolicySetEncodedH` on the schema the tables were
  compiled from, given `FromCompileSchema`, which the Rust tool assumes and does not check.
  `rust_cedarc_relink` has no hypothesis on templates or ids; what `cedarc relink` writes equals the
  compilation of the relinked set only under the conditions of `compileRelink_eq` (templates, metadata
  without sections, removed ids that are links, fresh added ids; [`DESIGN.md`](DESIGN.md) §9).
- `rust_cedarc_accepted`, `rust_cedarc_authorization`, `rust_cedarc_decision` and
  `rust_cedarc_accepted_compiles` restate `compilesT_accepted`, `authorization_correct_t`,
  `decision_correct_t` and `acceptedT_compiles` of the Rust output. The second and third keep the
  hypotheses of the Lean theorems (the request and entities conform, [`DESIGN.md` Definition
  9](DESIGN.md#def-conform), and are canonical, [Definition 10](DESIGN.md#def-canonical)) and conclude, as
  they do, a response or decision equal to Cedar's, or `OutOfMemory`. `rust_cedarc_accepted_compiles`
  says that `compileSetT` succeeds on an accepted set and that any bytes the Rust stages return are those
  of `compilePolicySetEncodedH`; it does not say that the Rust stages return. It takes, as
  `acceptedT_compiles` does, a well-formed schema with at least one request environment
  (`Cedarc.Schema.NonVacuous`): both compilers reject a schema with no request environment.
- `Verif.cedarc_cedarx_end_to_end`, `cedarc_cedarx_end_to_end_decision` and their `_t` variants
  (`verif/Verif/EndToEnd.lean`, in the package `verif/`, which requires `cedarc/verif` and
  `cedarx/verif`) compose `rust_cedarc_policy_set_encoded` and `rust_cedarc_schema` with the theorems
  of the cedarx kernel on checked inputs (`end_to_end_checked` and its variants). Under
  `RustCompilePolicySet` and `RustCompileSchema`, on inputs related to the Lean ones, the cedarx kernel
  decodes the compiled schema, and the compiled policy set when it has no templates (with templates,
  the decoding is a hypothesis); on every request and store that pass the checks of the compiled
  schema it returns Cedar's response or decision, or `OutOfMemory`. `verif/Verif/Axioms.lean` checks
  their axioms.
- Each top-level theorem has a `#print axioms` check in `cedarc/verif/CedarcProofs/Axioms.lean`.

The refinement theorems are partial: they say nothing when the Rust returns an error (Aeneas's
`Vec.push` can fail). That Rust does not fail where Lean succeeds is proved for `--schema` (§3) and
checked by the differential tests of `cedarx-integration/tests` and `cedarc/tests` for the rest.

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

**Totality.** The files `Total*.lean` of `cedarc/verif/CedarcProofs` prove the converse of
`rust_cedarc_schema` (`Totality.lean`, with the byte reader of `read.rs` in `TotalRead.lean`) and of
`rust_cedarc_relink` (`TotalRelink*.lean`), and the totality of single functions below
`compilePolicySetEncodedH`. The converse of `rust_cedarc_policy_set_encoded` is below
(completeness of the compilation of a policy set).

- `rust_cedarc_schema_total`: for any hash `H`, if `tablesOf s'` followed by `compileSchemaEncoded` returns
  the bytes `b`, then `tables_of` returns `ok (.Ok t)` with the bytes of `tablesOf s'`, and
  `compile_schema_encoded`, given a digest that holds `H` of them, returns `ok (.Ok r)` with
  `RBytes r b`. It assumes `b.size ≤ Usize.max`, since a `Vec<u8>` has no more elements and the Lean
  `ByteArray` has no bound, and `s'.environments.length ≤ Usize.max`, since `schema_wf` builds the list
  of environments in a `Vec` and its length is not in the output. The bounds on the intermediate vectors
  (the byte buffers, the node table, the eids of an entity node, the keys of `action_order`) follow from
  the bound on the bytes, and the bound on the bytes of `tablesOf` follows from the bound on the
  compiled schema (`tablesOf_size_le`).
- `rust_tables_of_total`: if `tablesOf s'` returns `t'` and `t'.size ≤ Usize.max`, then `tables_of s` returns
  `ok (.Ok t)` with `RBytes t t'`. `rust_tables_of_ok_iff`: `tables_of` returns bytes exactly when `tablesOf`
  returns bytes that fit in a `Vec`. `rust_tables_of_fails`: where `tablesOf` fails, `tables_of` does
  not return `ok (.Ok _)`. The last does not show that it returns `ok (.Err _)` and not a panic or
  a divergence: on an error path there are no Lean bytes to bound the vectors.
- `isAuthorizedP_linksDigest` and `decideP_linksDigest`: `isAuthorizedP` and `decideP` do not
  depend on the `linksDigest` field of the compiled set.

- `compile_relink_total` (`TotalRelinkNameEnc.lean`): for any function `H` on byte arrays, if
  `compileRelink H art' cesc' A R` returns `b`, then `compile_relink_1 art cesc a rm` returns
  `ok (.Ok (sp, rows, di))`, and for every digest `d` that is `H` of `di`, `compile_relink_2 sp rows d`
  returns `ok (.Ok r)` with `RBytes r b`. The function is split in two because the main crate hashes
  `di` between the calls (§3, "The hash"). The hypotheses are `b.size ≤ Usize.max` and `hdisz`:
  `di.size ≤ Usize.max` for the digest input of `relinkStage1`. `hdisz` does not follow from the
  first, since the digest input repeats the id of a template once per row that uses it, while the
  output has it once; if `di` exceeds `Usize.max`, the `Vec` push of the kernel fails and the Lean
  function returns. The proof covers the readers of `relink.rs` and `read.rs` (`TotalRelinkRead.lean`,
  `TotalRelinkWire.lean`), the decoder of the compiled schema (`decode_schema_tot`), and the choice
  of rows (`new_rows_tot'`); the chain is `compile_relink_total` from `compile_relink_total_of_bound`
  (the action key bound, proved by `decodeSchema_acts_bound`), from `compile_relink_total_of_decode`
  (that `decode_schema` returns).
- The totality of single functions below `compilePolicySetEncodedH`, each of the form "if the Lean
  counterpart returns, the kernel function returns `ok`", or "returns `ok`" under a bound on the
  lengths of its arguments (`clone_loop_total` instead assumes that the element clone returns each
  element unchanged and that the loop satisfies its unfolding equation):
  - `clone.rs`: the clone functions (`TotalClone.lean`, `clone_loop_total`).
  - `arena.rs`, `wire.rs`: the arena appenders, and the writers of a compiled policy set (`encode_program_total`,
    `encode_instr_total`, `encode_policies_total` and the writers of templates, link types and
    links, `TotalWire*.lean`), under `y.size ≤ Usize.max` for the bytes `y` of the Lean writer.
  - `authorizer.rs`: `enc_names`, `enc_sigs`, `policy_heads`, `append_sections`
    (`TotalArtifactH.lean`).
  - `load.rs`, `prog.rs`: `to_packed_prog_total`, the hints, `prefix_counts_spec`, `new_pos`, the
    `remap_*` functions, `drop_nop_jumps_spec`, `resolve_hints` (`TotalLoad*.lean`,
    `TotalProg.lean`).
  - `assemble.rs`, `canon.rs`: the canonicalization of jump tables (`sort_tbl_spec`,
    `canon_tbl_spec`) and `canonicalize` (`TotalAssemble.lean`, `TotalCanon.lean`).
  - `eq.rs`, `lub.rs`, `caps.rs`: the equality functions other than `cty_eq` and `fields_eq` (which
    `TotalWellFormed.lean` covers), `lub`, `subty`, the capability searches and the set operations on
    capabilities (`TotalEq.lean`, `TotalLub.lean`, `TotalCaps.lean`).

  The bounds are: the output of the Lean writer fits in a `Vec`; each escaped name fits in a `Vec`;
  the sum of the lengths of two vectors that a function concatenates is at most `Usize.max`; the arena
  fits; `instrs.length < Usize.max` for `prefix_counts_spec` and `drop_nop_jumps_spec`; and
  `UidKeysOk lits`, that the key of every uid literal (`8 + |encName ty| + |eid|` bytes) fits, for the
  two table functions. The bound on `instrs.length` does not follow from the output size, since
  `drop_nop_jumps` removes instructions from the output. We do not prove that `UidKeysOk` follows from
  the arena bound. These theorems do not state a platform assumption: `usize_max_ge`, that
  `Usize.max ≥ 2^32 - 1`, comes from `Usize.bounds_eq`.

**Completeness of the compilation of a policy set.** The files `Complete*.lean`,
`Completeness.lean` and `CompletenessBound.lean` of `cedarc/verif/CedarcProofs` prove the converse
of `rust_cedarc_policy_set_encoded`, of `rust_cedarc_policy_set_encoded_c` and, for every
well-formed, non-vacuous schema, of `rust_cedarc_schema`. `GUARANTEES.md` A7 states the theorems
and their hypotheses, and the docstrings of `Completeness.lean` and `CompletenessBound.lean`
define the measures that the hypotheses bound. The lemmas are grouped by part of the kernel:
`CompleteFull*.lean` (the full path, normalisation and the tree engine), `CompleteDecision*.lean`
(the decision path, `restrict`, `schedule`), `CompleteTemplates*.lean` (`compile_set_t_i` and the
link types section), `CompleteEncoder*.lean` (the expression compiler, the assembler,
`compile_prog` and the writer), `CompleteSchema*.lean` and `CompleteDecompile.lean`. Each lemma
states that the kernel function returns `ok (.Ok _)` on inputs related to Lean inputs on which
the Lean function succeeds, under a bound on a measure of the Lean inputs; the relation of the
results comes from the soundness lemma of the same function. The `Size*.lean` files bound these
measures by measures of the input.

Not proved, besides: the relation between a kernel error code and the Lean message.
`spec/CedarcSpec/Exec/Checked.lean` (`addActions`, `checkStore`, `isAuthorizedChecked`) is not ported: no path from
`compilePolicySetEncodedH`, `compileRelink` or `compileSchemaEncoded` reaches it. It is the semantics of the
checked runtime, whose Rust is `cedarx/kernel/src/schema.rs`, proved in
`cedarx/verif/CedarxProofs/CheckedEndToEnd.lean`.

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
`partial_fixpoint`s, so a refinement theorem starts from a Rust `ok`. That the translations do not
diverge follows from the Verus proof only through Charon and Aeneas, which are trusted. Proving it in
Lean takes a lemma per `partial_fixpoint` (576 in `CedarcKernel/Funs.lean`) that the function does not
diverge, by induction on the measure above and bottom-up, since each needs the lemmas of its callees.
`clone_expr_ok_n` (`CedarcProofs/Clone.lean`) has that shape for one group of three functions, and the
`Total*.lean` files have it for the functions that `tables_of`, `compile_schema_encoded` and
`compile_relink_1`, `compile_relink_2` call, and for the functions at the bottom of the call graph
of `compilePolicySetEncodedH` (§3). The typing pass (`type_policies`, `typing.rs` and the functions it calls in
`walk.rs`, `walk_c.rs`, `classes.rs`, `comb*.rs`, `subst.rs`, `validate.rs`) has them too
(`type_policies_total`, `type_policies_complete`), and the remaining functions of the policy
compile path and of `decompile_schema` have them in the `Complete*.lean` files (§3), in a
stronger form: under a bound on a measure of the Lean inputs, the function returns `ok (.Ok _)`
wherever the Lean function succeeds. The bounds exist because `Vec.push` fails at `Usize.max` in
Aeneas. The completeness theorems of `GUARANTEES.md` A7 compose these lemmas, so on the inputs
that satisfy their hypotheses every `partial_fixpoint` definition that the entry points call
returns. `GUARANTEES.md` G7 lists the functions of which a theorem states that they return `ok`.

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
