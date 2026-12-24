# Slicing a policy set to fixed request variables

Status: experimental, as defined in [`GUARANTEES.md`](../GUARANTEES.md) §3. It is behind the cargo feature
`slicing`, which `experimental` also enables. It is implemented in the kernel (`cedarx/kernel/src/slice.rs`) and
the main crate (`cedarx/src/slice.rs`), with differential tests, Verus contracts and Lean proofs
(`cedarx/verif/CedarxProofs/Slice*.lean`). The checks of [`DESIGN.md`](DESIGN.md) §3.6 cover it. The numbers of
§11 are those of `cedarx-integration/examples/slice_bench.rs`, which generates a synthetic set.

What the feature does. A host that always serves the same principal (and, optionally, the same action or
resource) loads the full-kind compiled policy set (`cedarc --full`, [`BYTECODE_DESIGN.md` Definition 2](BYTECODE_DESIGN.md#def-kind))
through a separate entry point that takes a `SliceWith`: the UIDs of the fixed variables
([Definition 1](#def-fixed)). The loader removes from the decoded program the instructions that can only run for a
request with another value of a fixed variable, and the policies whose result slot is then never written. The
result is a `SlicedPolicySet` ([Definition 3](#def-sliced)), a type of its own, smaller in memory. It answers only
matching requests ([Definition 2](#def-matching)); any other request is refused with
`AuthzError::InvalidForSlice`. For a matching request, the response is the one the unsliced set gives, in the same
policy ids (§7). The theorems (§7.3) hold under the hypotheses of the end-to-end theorems
([`GUARANTEES.md`](../GUARANTEES.md) §2): the request and the entities conform to the schema (the checked path
checks it), they are canonical, and the entities are closed (`es.Transitive`); and under the main-crate
hypotheses of §7.4. A set with templates is loaded unfiltered and keeps the same contract (§4.5).

The decision program is sliced too (`SlicedDecisionSet`, §14.2, `CedarxProofs.SliceDecision.end_to_end_sliced_decision`).
§14.1 lists the main-crate additions that serve a long-running host (`from_vec`, `SliceReport`, `check_store`,
`*_from_store`, `policy_original`).

Not covered (§5.6, §12): `MultiPolicySet`, `reload`, the entity overlay and `evaluate` on a sliced set,
filtering of templates and links, and a compacted literal arena (the arena is kept whole, §4.7). `PolicySet`, its
entry points, `from_bytes`, `from_bytes_with`, the format of the compiled policy set, the compiled schema and the bytecode do not
change in behavior; the kernel functions they run are unchanged (§4.9).

## 1. Problem and terms

A request has four variables: principal, action, resource, context.

<a id="def-fixed"></a>
**Definition 1 (Fixed variables).** The *fixed variables* of a sliced set are the subset of principal, action and
resource that the caller pins to an entity UID at load time. The caller gives them as a `SliceWith`, and the kernel
holds one flag per variable in `SliceFix`. At least one variable is fixed.

<a id="def-matching"></a>
**Definition 2 (Matching request).** A request *matches* a set sliced by the fixed variables when each fixed
variable of the request equals the pinned UID (same entity type and same id). In Lean, `Agrees fx req0 req` says
that `req` matches, where `req0` is the request that holds the pinned UIDs.

<a id="def-sliced"></a>
**Definition 3 (Sliced set).** A *sliced set* is a full-kind compiled policy set loaded for fixed variables so
that it answers matching requests with fewer instructions and policies in memory. The Rust type is
`SlicedPolicySet` (`UncheckedSlicedPolicySet` on the unchecked path); the kernel function `slice_program` builds
its program and returns a `Sliced` (program, effect bytes and `keep`, the list of the kept policy positions).
*Slicing* a set is loading it this way. The *unsliced set* is the same compiled policy set loaded by `from_bytes` or
`from_bytes_with` (`PolicySet`, `UncheckedPolicySet`). The decision kind has its own types (`SlicedDecisionSet`,
§14.2).

<a id="def-hier"></a>
**Definition 4 (Pinned hierarchy).** A *pinned hierarchy* gives, for each fixed variable, the full list of ancestors
of the fixed entity (its transitive closure, not its descendants), as a claim about the store of every request
(`SliceWithHierarchy` in Rust, `Pin` in the kernel). In Lean, `HierAgrees fx Pv req es` says that in `es` the entity
of each fixed variable of `req` has exactly the pinned ancestors `Pv v`; an entity absent from `es` has none. With a
pinned hierarchy the slicer also rewrites `in` tests (§13).

Decisions that bound the design:

- Only `==` scope constraints decide that a policy cannot apply. A policy with scope `principal == u`
  cannot apply to a request whose principal is not `u`; the same for `resource == u` and `action == a`.
  Anything that is not `==` (`in`, `is`, unconstrained) may apply and is kept.
- Templates and links are not filtered (a template set loads unfiltered with the same run-time check, §4.5). The
  goal is memory. Load time and run time are secondary, but the load must stay efficient. `PolicySet::from_bytes`
  is unchanged. The sliced load is a separate entry point.
- The guarantee is Verus for the kernel's safety and Lean end to end, with the same structure as the theorems for
  `fuse_program` (`LoadProg`) and for the entity overlay. It covers matching requests only.

Terms defined elsewhere and used below: the decoded program
([`BYTECODE_DESIGN.md` Definition 10b](BYTECODE_DESIGN.md#def-decoded-program); the Rust `Program` has the fields
`ops`, `lits`, `heights`, `cap`, `find_principal`, `find_resource`, `cedarx/kernel/src/prog.rs:222`), `wf`
(`prog.rs:458`), the result slots (`nres` of them, one per static policy on the full kind), `successors`
(`prog.rs:567`), `fuse_program` (`prog.rs:1003`) and the `Compiled`/`ProgSim` pairing of the Lean proofs
(`CedarxProofs/ProgRun.lean`, `Fuse.lean`).

## 2. What compiled programs look like

Compiling small sets with the Rust `cedarc` (`cedarc --full`) and decoding them with `cedarx_kernel::decode_policy_set`
shows the following facts, which also hold on the 1368-policy benchmark set of §10.

**A block starts with its scope tests.** A policy pinned to `principal == u` has, at the start of its block,
the four instructions

    ldvar_ principal ; pshref UID a ; eqcell ; jmpfal L

with `a` the address of a UID literal in `lits` (`PushRef(TAG_UID = 3, a)`, `Op::Eq`, `Op::JmpFalse(L)`
in the Rust names). The same shape appears with `resource` and, for an action constraint that the class
dispatch did not already settle, with `action`. Two forms of the false branch occur:

- *skip form*, when the block needs an error handler: `L` is the end of the block and the slot is never
  written (slot stays 0). Example, from a small set: `16: ldvar principal; 17: pshref alice; 18: eq;
  19: jmpfal 29; 20: trybeg 28; ...; 29: <next block>`.
- *value form*, when the block has no handler: `L` is `pshbol false` followed by the shared `setres k`:
  `33..36: ldvar principal; pshref bob; eq; jmpfal 40; 37..39: <condition>; jmp 41; 40: pshbol false;
  41: setres 1`. A false scope test then writes status 0 into slot `k` explicitly.

A second scope test of the same block (a pinned resource after a pinned principal) is compiled inline as a
value (`ldvar resource; pshref r; eq; jmp L2`) and is not a branch.

**Dispatch.** `jmpact tbl d` (the action classes) occurs once per set that has an `action ==` or
`action in` constraint, always when the compiler splits by action (`doc_sharing` and every `cbm/` case with an action
constraint). `jmpuid v tbl d` occurs when `paysPinned` holds
([`COMPILER_DESIGN.md`](COMPILER_DESIGN.md) §6.1). In the benchmark set of §10 (1368 policies, 18 principals) it occurs in 8
tables with 144 entries in total, and 1937 principal windows remain outside the tables: the dispatch is per
leaf of the tree (action class, type split), so a leaf with few pinned items is not indexed. Most of the
principal-pinned code is reached through windows, so a slicer that rewrote only `jmpuid` would leave it in place.

**Sharing.** No code is shared between blocks, with one exception that matters: a policy whose action
is `in [a1, a2]` is emitted once per action class, so its slot is written by several blocks, at most one of
which runs on a request (the classes are exclusive). Removing a policy therefore means removing every one of
its blocks; the removal is by reachability, not by looking for one block. A block is not delimited by any
marker; the slicer does not need its extent, because it never looks for blocks. It marks what is
reachable and drops the rest (§4.1).

**`action ==`.** A constraint `action == a` is settled by the `jmpact` of the class dispatch: the policy
is in the block of class `a` only. With the action fixed, `jmpact` becomes a jump to the class's target.
The dumps have no `action` window.

**Tests that are not branches.** `==` tests in value position (a resource test after a principal test; a
`resource == r` that is the second conjunct) are not folded (§4.1, "not covered").

## 3. What slicing keeps

The sizes are of the decoded program as `UncheckedPolicySet::from_bytes` holds it: 40 bytes per `Op`
(`size_of::<Op>()`), 4 bytes of `heights` per instruction, the literal arena, and the heap payloads of
`Op`s (attribute names, tables). The columns "memory" are the bytes of a clone of the program (`ops`,
`lits`, `heights`) read from a counting allocator, so Vec slack is excluded.

### 3.1 The benchmark cases

The rows below are cases of `benches/` and `cbm/oopsla/github` (a task of the cedar-benchmarking corpus, see
`README.md`), compiled with `cedarc --full`. The
principal and resource `==` tests are 4 in `k8s_authz`, 606 in `doc_sharing`, and 7 resource tests in
`verified_access`; `cbm/oopsla/github` has none. The rows are the cases that have principal or resource pins,
and `cbm/oopsla/github` for the action; "kept ops" is the mean over the UIDs that occur
in the program (max in the next column); "memory" is the program with the worst UID of that variable, as a
share of the full program.

| case | ops | policies | principal/resource `==` tests | `jmpuid` entries | fixed | UIDs | kept ops, mean | kept ops, max | memory, worst UID | slots kept, worst |
|---|---|---|---|---|---|---|---|---|---|---|
| acl_scan | 102 | 20 | 0/0 | 20 | principal | 20 | 6.9% | 6.9% | 12.3% | 1/20 |
| doc_sharing | 7103 | 406 | 606/0 | 75 | principal | 25 | 17.1% | 19.0% | 19.6% | 74/406 |
| doc_sharing | 7103 | 406 | 606/0 | 75 | action | 4 | 11.0% | 28.1% | 28.6% | 197/406 |
| k8s_authz | 762 | 24 | 4/0 | 0 | principal | 2 | 93.8% | 97.2% | 97.4% | 23/24 |
| k8s_authz | 762 | 24 | 4/0 | 0 | action | 7 | 37.3% | 50.7% | 52.8% | 16/24 |
| verified_access | 427 | 17 | 0/7 | 0 | resource | 7 | 65.7% | 66.5% | 67.1% | 17/17 |
| verified_access | 427 | 17 | 0/7 | 0 | action | 1 | 86.7% | 86.7% | 87.2% | 15/17 |
| cbm/oopsla/github | 231 | 8 | 0/0 | 0 | action | 4 | 20.6% | 33.8% | 34.1% | 8/8 |

What this says.

1. Compaction pays where a variable splits the code into disjoint parts: the action (`doc_sharing` keeps
   11.0% of the instructions on average, `cbm/oopsla/github` 20.6%), and the principal where the compiler
   pinned many policies (`acl_scan`, `doc_sharing`).
   It pays little where the set has few pins (`k8s_authz`/principal: 94% kept; `verified_access`/action: 87%).
2. `cbm/oopsla/github` has no `principal ==` tests, so the use case of §10 is not represented in the
   `cbm/` row; §10 builds it.
3. The literal arena is the floor on small sets: `cbm/oopsla/github` keeps 34.1% of the memory with 33.8%
   of the instructions at most, and `acl_scan` keeps 12.3% of the memory with 6.9% of the instructions,
   because the arena stays whole (§4.7).
4. Zero-write stubs (value form, `pshbol false; setres k` left after a dropped scope test) are 0 in every
   row of the table except `verified_access`/resource (6 to 7); `saas_tenants`, which has no row, has 2. §4.4
   keeps them.

## 4. Design

The algorithm and the per-request check are Rust in the kernel (`cedarx/kernel`, `no_std`, the subset that Verus and
Aeneas accept). The API and the selection of the policy ids are Rust in the main crate (`cedarx/src`, not
translated). Verus proves the kernel's safety and the well-formedness of the output; Lean 4 in
`cedarx/verif/CedarxProofs` proves the semantics and the end-to-end theorems.

### 4.1 The algorithm

The module `cedarx/kernel/src/slice.rs` works on the decoded, unfused `Program` that
`decode_policy_set` returns (the program `PolicySet::from_bytes` runs), and returns a new `Program` that
satisfies `wf`, so that `fuse_program` can follow it (§4.2).

Inputs: the program `p`, the effect bytes `effects` (one per static policy; `nres = effects.len()`), the
packed request `rq0` that holds the fixed UIDs with its variable addresses `vars0` (the same packing the VM
reads requests in), and the three flags `fx` that say which variables are fixed.

    pass 1  rewrite and mark. For pc in 0..n in order, if reach[pc]:
              let op = ops[pc] after the rewrite below
              mark its successors (the `successors` of prog.rs, plus every target of a jmpact/jmpuid table
              and its default); if op is setres/seterr k then used[k] = true
    pass 2  elide and count. kept[pc] = reach[pc], except for a marked `jmp t` with pc < t and no kept
              instruction in pc+1..t (scanned backward, §15);  newpc[pc] = number of kept instructions
              before pc;  rank[k] = number of used slots before k
    pass 3  emit. For each kept pc in order: take ops[pc] (swap with a placeholder), retarget its jump
              targets through newpc, renumber its slot through rank, push it and heights[pc] onto new vectors

All jumps go forward (`verify`), so one pass in `pc` order sees every predecessor of an instruction before
the instruction. The rewrite of pass 1, on a marked instruction, is:

- `JmpUid(v, tbl, d)` with `v` fixed, and `JmpAct(tbl, d)` with the action fixed: replace by `Jmp(t)`, where
  `t` is `jmp_uid`/`jmp_act` of the fixed UID on `tbl` and `d` (`kernel/src/exec.rs:1285`, `:1235`). The call
  is `jmp_uid(&empty, rq0, &p.lits, &empty, vars0, v, tbl, d)` and `jmp_act(&empty, rq0, &p.lits, &empty, a, tbl,
  d)` with `a = vars0.action`: `st` (the store segment) and `wk` (the work segment) are empty vectors, because
  the fixed variable's address `a` is in the request segment (`SEG_REQUEST`) and the table's literals are read
  from `li = p.lits`. This is the target the VM would take, computed by the VM's
  own function, so the rewrite does not depend on a second implementation of the table search. `JmpUid` on
  `Context` is left as it is.
- `PushBool(c)` followed by `JmpFalse(t)` or `JmpTrue(t)` (§15): replace `ops[pc]` by `Jmp(u)`, where `u` is `t` if the branch is
  taken for `c` and `pc + 2` if it is not. The pair leaves the stack as it found it, so the same `u` is where the
  pair goes on. `ops[pc+1]` stays in place and is marked only if another jump reaches it.
- the four instructions `ops[pc..pc+4]` (half-open) are `LoadVar(v)`, `PushRef(TAG_UID, a)`, `Eq`, `JmpFalse(t)`,
  with `v` fixed and `cell_eq` of the fixed UID's cell and the literal's cell false (`exec.rs:297`): replace `ops[pc]` by
  `Jmp(t)`. The three instructions `ops[pc+1..pc+4]` stay in place and become unreachable unless another jump
  reaches them. If `cell_eq` is true, nothing is rewritten: the scope test passes and the code after it is
  needed anyway.

A rewritten window has the same height before and after (`ldvar; pshref; eq` leave +1 and `jmpfal` pops it,
so `heights[t] = heights[pc]`), and `Jmp(t)` has effect (0, 0) with `t` at height `heights[pc]`, so `wf`
holds without running `verify` again, as for `fuse_program` (`lemma_fuse_wf_at`). A table's targets have the
height of the `jmpuid` for the same reason.

Pass 3 fails (`SliceError::Internal`) if a marked instruction has an unmarked successor or a slot that is not
`used`, if a kept instruction is not marked, or if a marked instruction that is not kept is not a `jmp t` to a
later marked `t` with `newpc[t] == newpc[pc]` and a kept instruction at that image. With the pass-1 marking this does
not happen; the check is what lets the proofs treat pass 1 and the choice of `kept` as untrusted (§7.2): the
correctness proof needs only that the marked set contains pc 0 and is closed under `successors`, which pass 3
establishes before it returns `Ok`, not that pass 1 marked the least such set or that `elide_jumps` found every
elidable `jmp`. Dropping an instruction because pass 1 forgot to mark it cannot return `Ok`.

Not covered (does not make the result wrong, only larger): `==` tests in value position (the inline second
test of a block); the `pshbol false; setres k` stub left by a false scope test of value form (the policy
keeps its slot and two instructions; the `jmp` that the rewrite leaves in front of the stub is not copied, §15); `==` tests where the compiler put the test after a handler; `in`
constraints under `SliceWith` (only `==` decides there; `SliceWithHierarchy` rewrites `in`, §13). The benchmark cases contain few of the first two (§3.1, item 4). Removing the stub
takes a pass that finds the pairs and counts their predecessors, and a proof for it.

The slot rule. After pass 1, slot `k` is *used* if a marked `setres k`, `seterr k` writes it. A slot that is
not used keeps status 0 on every run on a matching request (§7.1), so the policy cannot appear in any list
of the response. Those policies are removed from the header and the slots are renumbered (§4.3). A policy
that the compiler had already reduced to no write at all is removed too: it was never in any response.

Cost. There are three passes over the instruction array and one over the slots (pass 2 is two scans of the array:
`elide_jumps`, backward, and the running count). They cannot be merged: `kept` needs the complete marking of pass 1,
`newpc` (pass 2) needs `kept`, and the emit (pass 3) needs `newpc`. Pass 1 examines only the marked instructions for
the rewrite and reads one `reach` byte for each of the others, pass 2 is a running count over those bytes, and
pass 3 moves only the kept instructions. On the benchmark set of §10, pass 1 examines about 1,950 of the 33,119
instructions and pass 3 moves 1,933 (§11.1, §15.4). There is no hashing and no allocation except the output
vectors (`ops`, `heights`) and the arrays `reach` and `kept` (n bytes each), `newpc` (4n bytes) and `rank`
(4 nres bytes), freed at the end. The drop of the old program visits every `Op` to free its payload. §11.1 has the
load time against `from_bytes`.

Alternatives considered for the algorithm.

- *Rewrite only, no compaction* (jump threading). Does not reduce memory; rejected by the goal.
- *Filter at decode time*: skip the instructions of blocks that cannot apply while decoding. Lowers the load
  peak too, but needs the jump structure before the instructions are read and changes `decode_program`, which
  is verified, and the format rules ([`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §4.3) say a decoder reads every
  instruction. Rejected; the peak stays equal to a plain load (§4.8).
- *Block detection by markers* (find the block of policy `k` and cut it). The compiler emits no markers and
  a policy can have several blocks (§2). Rejected: the slicer works by reachability.
- *Abstract interpretation with constant stack cells* (fold any `==` that has a known value, including value
  form). More general; needs a per-pc abstract stack, joins, and a larger proof. It would remove the stubs
  and the inline tests.
- *One pass for mark and emit*: not possible, because `newpc` needs the complete mark.

### 4.2 `LoadProg` and `fuse_program`

The decoded program, sliced, may then be fused. The sliced program satisfies `wf`, so
`fuse_program` applies to it unchanged. The program a set runs is one of

    kps.prog                         (unsliced, from_bytes)
    fuse_program kps.prog            (unsliced, from_bytes_with)
    sp.prog                          (sliced)
    fuse_program sp.prog             (sliced, with optims)

and the theorems use `LoadSliceProg sp q := q = sp.prog ∨ fuse_program sp.prog = ok q` (`SliceEnd.lean`), the
counterpart of `LoadProg` (`Fuse.lean`), which does not change. The input of `slice_program` must be unfused: it
returns `SliceError::Fused(pc)` if it meets a superinstruction (the decoder never produces one).

What is preserved and how:

| item | in the sliced program |
|---|---|
| `heights` | the height of each kept instruction, copied |
| `cap` | unchanged (a bound, not an exact maximum; `wf_at` needs only `hs <= cap`) |
| `find_principal`, `find_resource` | recomputed by `uses_entities` on the kept instructions (verified, hints only) |
| jump targets, `trybeg` handler, table targets and defaults | `newpc[t]`, the number of kept instructions before `t`; for a `t` that is an elided `jmp` this is the image of the kept instruction it leads to (§15) |
| `setres k`, `seterr k` | `rank[k]` |
| literal arena `lits` | moved unchanged; addresses in `PushRef`, tables and `mkrec_` stay valid (§4.7) |
| `nres` | the number of used slots = `keep.len()` |
| header (policy ids, effects) | the kept entries only, in order (§4.3) |

### 4.3 Renumbering against keeping the header

Two ways to treat a dropped policy.

A. Keep its header entry and its slot. Response indices equal the unsliced set's, and the theorem is
simplest (`res` is the same vector). The cost: on the set of §10 the 1368 `PolicyInfo` entries (32 bytes each,
43.8 KB) stay in memory next to a program of 90,760 bytes (§11.1), with the policy ids, and a per-thread `Vm.res`
of 1368 bytes.

B. Remove it and renumber the slots of the kept policies, in order. Response indices refer to the
sliced set; `original_index(i)` gives the position in the header of the compiled policy set. The program's slot operands
are rewritten (`rank`), which pass 3 does anyway for the targets.

B is implemented, because memory is the goal and A keeps the whole policy table of the compiled policy set. The theorem is
stated in policy ids, which are the same in both. `keep : Vec<u32>` (4 bytes per kept policy) is stored in the
set. The effect bytes are filtered in the kernel (`effects[j] = old[keep[j]]`). The ids are filtered in the main
crate (§7.4, item 1). A caller that depends on response indices must go through `original_index`; this is the
cost of B and is documented on `Response`.

### 4.4 Which policies are removed

The rule implemented is reachability under the fixed UIDs, not a syntactic look at the scope. Consequences,
all consistent with the rule that only `==` decides:

- A policy with an `==` constraint on a fixed variable and a different UID loses every block whose entry is
  a dispatch entry or a window (§2); its slot is unwritten and the policy is removed.
- A policy with an `is` or no constraint on the fixed variable keeps its blocks. A policy with an `in` on
  the fixed variable keeps its blocks under `SliceWith`; under `SliceWithHierarchy` (§13) an `in` window
  whose group is not in the pinned closure is removed like an `==` window.
- A policy of the value form with a false scope test is kept as two instructions and a slot (the stub).
- A policy that the compiler never wrote to a slot is removed. It could not be in a response.
- A policy with `==` on a fixed variable and the *same* UID is kept; the test stays (it is true; removing
  it needs the known-true rewrite, not done).

### 4.5 Template sets: loaded unfiltered, same contract

A set with templates (the links section is present, `table.links.templates` is non-empty) is loaded as
`from_bytes` would load it: no instruction, policy or link is removed, `keep` is `None`, `original_index(i) = i`, and `fuel` is the program's own length. The `SlicedPolicySet` still stores the `SliceWith`
and still rejects with `InvalidForSlice` every request that does not match, so the contract of every
`SlicedPolicySet` is the same: it answers matching requests, with the unsliced set's response, and rejects
the others. The set saves no memory.

What the theorem says for such a set. The program, the links and the link index are those of `from_bytes`
(or `from_bytes_with`), so the response of a request is the one `end_to_end_t` gives, with the same indices, and
the theorem has no `Agrees` hypothesis. The per-request check (`slice_matches`, §7.3) only decides which
requests the API accepts. The sliced run is `is_authorized_f` with `fuel = |fp|`, which `is_authorized_eq_f`
equates to `is_authorized` (§4.9). The statement is `end_to_end_sliced_t`, a corollary of `end_to_end_t` and
`is_authorized_eq_f`, in `SliceEnd.lean`.

Why not filter the static part of a template set. Correct, and it would save memory on the static policies,
but the links follow the static policies in the header and in `res` (`n - nl` is the first link slot), so
renumbering the static slots shifts every link index, and the proofs of `LinksRun.lean` (2062 lines) are
about the unshifted layout. It is not done (§12). A relinked compiled policy set
(`cedarc relink`) has templates and is loaded unfiltered too.

### 4.6 The decision program

`SlicedPolicySet` exists for the full kind only, as a type, not as a runtime check. There is no
`SlicedPolicySet<Decision>`. `SlicedPolicySet::from_bytes` on a compiled policy set of kind decision returns the existing
kind-mismatch `LoadError` of `UncheckedPolicySet::load`, wrapped in `SlicingError::Load`. The decision program
has its own types, `SlicedDecisionSet` and `SlicedDecisionSession` (§14.2). The rewrite and the compaction
apply to a decision program as they stand (its blocks start with the same windows, and `haltpg` ends the
program); what differs is `nres = 1`, the header that lists all policies against one slot, and the end-to-end
theorem (`end_to_end_sliced_decision`).

### 4.7 The literal arena stays whole

Dropped policies leave their literals in `lits`. Compacting the arena would need new addresses in every
`PushRef`, in every table entry (and the tables' sort order depends on the fingerprints, not the addresses),
in `mkrec_` keys, and in the nested addresses inside set and record literals. That is a relocation proof of
the size of the compaction itself. On the benchmark the arena is 5,708 bytes: 0.4% of the 1,462,944-byte
unsliced program and 6.3% of the 90,760-byte program sliced to one principal (§11.1). On small sets it is the
floor of the memory kept (§3.1, item 3). The arena is kept whole, so a set with large literals keeps all of them.

### 4.8 Memory not saved

The peak during load equals the unsliced load's: the compiled policy set is decoded in full, then cut. After the
load, the freed blocks go back to the allocator; the process RSS falls only if the allocator returns them
(glibc does for large blocks, not always for small). §11.1 reports the live heap, as `examples/memory.rs`
does, and the RSS after `malloc_trim(0)`.

### 4.9 Fuel

`exec_prog` (`exec.rs`) runs the loop with `fuel = p.ops.len()`, passed as the last argument of `run_prog`. The compiled program halts within that many steps because its jumps and handlers go forward.
The sliced program has fewer instructions, so its fuel would be smaller than the original's, and the
theorem "the sliced run returns what the original returns" would have to say "or `OutOfFuel`"
unless the sliced run takes at most `|p'|` steps. That holds for compiled code (each instruction runs
at most once on a run), but the proofs of the compiler show `prun cp.instrs.size cp req es = .done _` (the
bound is `|c|`), not that no instruction repeats, and `verify` allows a handler before the instruction that
raises (`run_prog`'s comment). `steps(c') <= |c'|` does not follow from what the compiler proofs state.

The options are (a) pass the original instruction count as the fuel of the sliced run; (b) prove that no
instruction repeats in compiled code (a change in the proofs of the compiler); (c) check at load a structure that
makes sliced programs loop-free, so that their own length suffices. (a) is implemented. It leaves no gap in the
statement, since the fuel is a bound that the proof takes as a parameter and the theorem for the sliced run is
stated at the original step count; it adds no load-time pass and no new failure; and the sliced run executes the
same loop as the unsliced one, so its speed is that of the existing VM. (c) needs a pass that carries, for each
instruction, the largest handler target active on some path to it (set by `trybeg`, cleared by `tryend`) and
rejects the program if an instruction at or past that target can run while the handler is active, and it adds a
way for a load to fail, to buy a bound that (a) already has. The sliced run takes at most as many steps as the
original (each kept step stands for one or more original steps; `rewrite_sim` and `compact_sim` of §7.3 state it),
so fuel `|p|` suffices, and the theorem keeps its form.

Consequence on shared code. `kernel/src/exec.rs` and `kernel/src/authz.rs` have `exec_prog_f(p, fuel, ...)` and
`is_authorized_f(p, fuel, ...)`, copies of the bodies of `exec_prog` and `is_authorized` with `fuel` in place
of `p.ops.len()`. `exec_prog` and `is_authorized` keep their own bodies, so their signatures, their Verus
specs and the statements of all existing theorems are unchanged, and the hot path of the unsliced set takes no
extra argument. `fuel` is the step bound of the run of the main program only; the runs of the template, link and
forbid programs keep calling `exec_prog`.

The Lean side. The existing theorems tie the fuel to the length of the program they run:
`ProgRun.exec_prog_correct` has `ho : pexec c.instrs.size … = .done r`, and `Authz.FullProgOK` is stated over
`exec.exec_prog`. The sliced run is the case where they differ: the program is `c'`, the bound is `|c|`. The
fuel-generic forms are proved, in the existing files, with the statements without the fuel as corollaries:

- `ProgRun.exec_prog_f_correct` takes the step count `m` of `ho` and the Rust fuel `F` with `m ≤ F`:

      theorem exec_prog_f_correct (hplat) (hwf : Heights.WfP p) (hprog : FProgSim c p la)
          (henv0, hsto0, hlarge : as in exec_prog_correct) (wk stack refs fields res) (nres : Std.Usize)
          (F : Std.Usize) (m : Nat) (hm : m ≤ F.val) (r : Array UInt8)
          (ho : ProgSem.pexec m (InstrSem.Env.of c req es) (ProgSem.PState.init nres.val) = .done r) :
        exec.exec_prog_f EI p F nres st rq wk stack refs fields vars ents res ⦃ out =>
          (out.1 = .Ok () ∧ ResR out.2.2.2.2.2 r) ∨ out.1 = .Err .OutOfMemory ⦄

  `exec_prog_correct` is the case `F = Vec.len p.ops`, `m = c.instrs.size`, through `exec_prog_eq_f`, which
  proves that the two Lean functions agree at that fuel.
- `Authz.FullProgOK_f`, `is_authorized_run_f`, `is_authorized_correct_f` and `is_authorized_ordered_f` are
  the forms of `FullProgOK`, `is_authorized_run`, `is_authorized_correct` and `is_authorized_ordered` for
  `authz.is_authorized_f`; the forms without the fuel are corollaries with `F = Vec.len p.ops` through `is_authorized_eq_f`.
- The sliced end-to-end theorems run `is_authorized_run_f` on `FullProgOK_f`, which `SliceEnd.progRun_sliced` proves
  from `exec_prog_f_correct` with `F = fuel`, `m = |c|` and `hm` from `hfuel : fuel.val = |p|` and `|c| = |p|`
  (`hprog.size`). The template theorem needs only the forms without the fuel, since there `F = |fp|`.

## 5. API

### 5.1 Names

| name | what |
|---|---|
| `SliceWith` | the UIDs to slice by: `SliceWith::new().principal(uid).action(uid).resource(uid)`, each optional; at most one each |
| `SliceVar` | `Principal`, `Action`, `Resource` |
| `SlicingError` | construction errors (§5.4) |
| `SlicedPolicySet` | the checked sliced set, `Full` kind only, a type of its own |
| `SlicedSession<'a>` | a session on a `SlicedPolicySet` and a `Store`, as `Session` is on a `PolicySet` |
| `AuthzError::InvalidForSlice(SliceVar)` | the request's variable does not match the `SliceWith` |
| `SlicedPolicySet::from_bytes(&Arc<CompiledSchema>, &[u8], &SliceWith, &SliceOptions)` and `from_vec` | constructors. `SliceOptions { optimize, hierarchy }` selects the load-time rewrites and the ancestors of the fixed entities |
| `SlicedPolicySet::original_index(i: u32) -> u32` | the position of sliced policy `i` in the header of the compiled policy set |

Under `internals`: `UncheckedSlicedPolicySet`, with the same two constructors without the schema argument.
The experimental API is behind the `slicing` feature (`experimental` enables it and `overlay`).
There is no unchecked sliced session: the tests and the benchmark use the packed-level `is_authorized_into` of
`UncheckedSlicedPolicySet` with a `Vm`. Kernel names (`slice_program`, `slice_matches`, `SliceFix`, `Sliced`,
`SliceError`, `exec_prog_f`, `is_authorized_f`) are not public API of the main crate.

### 5.2 What the caller writes

    let with = SliceWith::new().principal(EntityUid::parse_type("User", "alice"));
    let set = SlicedPolicySet::from_bytes(&schema, &artifact, &with, &SliceOptions::default())?;
    let mut session = SlicedSession::new(&set, &store);
    session.is_authorized(&request)?     // Err(AuthzError::InvalidForSlice(SliceVar::Principal)) if request.principal != alice
    set.original_index(i)                // position of policy i in the header of the compiled policy set

Other methods of `SlicedPolicySet`: `slice_with()`, `compiled_schema()`, `metadata()`, `policies()`, `policy(i)`,
`len()`, `is_empty()`, `templates()`, `links()` (as `PolicySet`), and the packed-level `is_authorized(vm, store,
req)` and `is_authorized_into(vm, store, req, out)`. `len()` is the number of kept policies.
`slice_with_hierarchy()`, `report()`, `policy_original(i)` and `check_store(&store)` (§14.1). `SlicedSession` has
`new`, `set_store`, `is_authorized` and `is_authorized_into`.

### 5.3 Structure and what is duplicated

`PolicySet` and its hot path are not changed. A `UncheckedSlicedPolicySet` holds an
`UncheckedPolicySet<Full>` built from the sliced table by the existing machinery, plus `fuel: usize` (the
original program's instruction count), `keep: Option<Box<[u32]>>` (4 bytes per kept policy; `None` for a template set, where
`original_index(i) = i`, since an empty `keep` is also the one of a set that keeps no policy), the `SliceWith`, and the packed fixed request (`Vec<u8>`, three
addresses, three flags; a few hundred bytes). `SlicedPolicySet` holds that, plus the `Arc<CompiledSchema>`.

To build the inner set without changing the behavior of `from_bytes`, `UncheckedPolicySet::load` is split into
`decode_policy_set`, `check_kind(&table, bytes)` and `finish(table, bytes, optims)` (the rest of `load`: the
metadata, the policies, the fuse, the links, the struct). `load` calls the three in order; the sliced
constructor calls decode, `check_kind`, then replaces `table.prog`, `table.effects` and `table.ids` with the
sliced ones and calls `finish`. `load` is a cold function, and the existing differential tests cover the split.
The alternative, copying `finish` into the sliced loader, leaves `load` untouched but lets the two copies diverge.

What the sliced types duplicate, because they may not add a branch or a field to the existing entry points:

- `UncheckedSlicedPolicySet::is_authorized_into`: the exchange of the `permits` and `forbids`
  vectors with `out` and `vm.spare`, and the decision assembly of `UncheckedPolicySet::is_authorized_into`,
  with `is_authorized_f(..., self.fuel)` in place of `is_authorized`.
- A sliced counterpart of `is_authorized_hinted` (the plain and the `Hinted` paths). The
  `turbo-memo` path is not duplicated: a sliced set never uses the memos (speed only; stated in the docs);
  the `Hinted` path of `turbo` is used as in an ordinary set. The copy is needed because
  `is_authorized_hinted` is a private free function of `authz.rs` that calls `is_authorized`; the sliced copy
  calls `is_authorized_f`.
- `SlicedPolicySet::is_authorized`, `is_authorized_into` (the checks, then the unchecked sliced call), and
  `SlicedSession` with its `pack` and the two entry points.

None of this code is on a path that an existing type runs.

Visibility. `slice.rs` is a sibling of `authz.rs`, so it cannot read the private members of
`UncheckedPolicySet`. The changes in `authz.rs` that it needs are visibility and moved code, no behavior:

| item | edit | used by |
|---|---|---|
| `UncheckedPolicySet::prog` (private field) | new accessor `pub(crate) fn prog(&self) -> &Program`, in the block of `klinks()`, `kindex()`, `effects()` that already exists (`cedarx/src/authz.rs:776`) | the sliced `is_authorized_into` and its hinted copy |
| `UncheckedPolicySet::hinted` (private) | `pub(crate)` | the sliced `is_authorized_into` |
| `UncheckedPolicySet::check_kind`, `finish` | new `pub(crate)` associated functions, the two parts of `load` (below) | the sliced constructors |
| fields `policies`, `tpl`, `effects`, `metadata` | not made visible: only `finish` (in `authz.rs`) builds the set, and `slice.rs` reads them through the accessors that exist (`policies()`, `templates()`, `links()`, `metadata()`, `effects()`) | |
| `is_authorized_hinted` | not made visible: copied (above) | |
| `same_schema`, `placeholder` | `pub(crate)` | the sliced constructors; `SlicedPolicySet::check` repeats the three lines of the private `PolicySet::check` |

The fields of `Vm` that the exchange needs (`work`, `stack`, `refs`, `fields`, `res`, `tres`, `spare`) are
already `pub(crate)` (`cedarx/src/vm.rs:42`), as are `vars(req)` (`vm.rs:73`) and the `arena` fields of `LoadedRequest`
and `UncheckedStore`.

### 5.4 The per-request check: reject, not fall back

A request whose principal, action or resource differs from a fixed one is refused with
`AuthzError::InvalidForSlice(var)` (`AuthzError` is `non_exhaustive`, so the new variant is compatible), naming
the first differing variable in the order principal, action, resource. The check is the kernel function
`slice_matches` on the packed request. It runs in `UncheckedSlicedPolicySet::is_authorized_into` (so
every way to run a sliced set is guarded) and, on the checked path, after the compiled-schema check of the
request (`check_loaded`), so a request that is not valid for the schema is reported as
`AuthzError::Invalid` as for a `PolicySet`.

The alternative, falling back to an unsliced evaluation, needs the full program in memory, which is what the
feature removes, or the bytes of the compiled policy set and a lazy load on the first mismatch (163,743 bytes on the set of §11.1,
11% of the unsliced program's 1,462,944 bytes, and a load paid by that request). Rejection is implemented. A caller who wants a fallback holds a second,
unsliced set and calls it on `InvalidForSlice`.

`SliceWithHierarchy` (§13) adds a second check, after this one: the ancestors of each fixed entity in the
request's store must be the pinned ones. A mismatch is `AuthzError::InvalidHierarchyForSlice(var)`.

Why the check is not optional: a request for another principal on a sliced set would not fault; it would be
answered with the policies of the sliced principal only, a wrong but plausible decision. The check turns that
into an error at the one place every request passes.

### 5.5 Errors and validation

`SlicingError` (`non_exhaustive`, `std::error::Error`):

| variant | when | recoverable |
|---|---|---|
| `Load(LoadError)` | the decoder, the kind check (a compiled policy set of kind decision), the schema-id check; the existing `LoadError`, reused | by loading another compiled policy set |
| `Empty` | `SliceWith` with no variable fixed (there is nothing to slice by) | by fixing a variable |
| `Layout(LayoutError)` | a fixed UID or a pinned ancestor that cannot be laid out (a type or id beyond the format's limits) | by another UID |
| `Kernel(SliceError)` | the kernel refused the program (below) | by another compiled policy set |
| `HierarchyMismatch` | `SliceOptions::hierarchy` pins other UIDs than the `SliceWith` it is given with | by passing the same UIDs |

Kernel `SliceError`: `Fused(pc)` (a reachable instruction is a superinstruction, which pass 3 refuses: caller
error, the decoder never produces one), `Size` (a program of `NO_HEIGHT` instructions or more, or more than
`u32::MAX` policies), `Slot(pc, k)` (a marked `setres`/`seterr` writes slot `k >= nres`: the original would fault at
run time; decoders accept such a compiled policy set, so the load fails rather than guess), `Vars(v)` (the fixed
variable's address in the fixed request is not a UID: cannot happen for a request packed by `LoadedRequest`),
`Pin(v)` (a pinned ancestor address is not a UID in the request segment, or two pinned ancestors of one
variable are equal; §13), `Internal(pc)` (pass 3's closure check failed, which only a defect in pass 1 causes; no program is returned). `SlicingError::Kernel`
prints the kernel error with `{:?}`, since `SliceError` has no `Display`. A compiled policy set of kind decision is `SlicingError::Load`
with the message of `check_kind` for the full-kind loaders; the decision loaders (§14.2) accept it. Every error is
fatal for the load and returned to the caller; none is logged (the crate has no logging). A template set does
not reach `slice_program`.

| input | required | type and limits | on failure |
|---|---|---|---|
| bytes of the compiled policy set | yes | as `from_bytes` | `Load` |
| `SliceWith` | at least one variable | each an `EntityUid`, packed with `pack_uid` within the format's limits; not checked against the schema (an unknown fixed type keeps nothing pinned to it, and every matching request fails the schema check) | `Empty`, `Pack` |
| request at run time | valid for the schema (checked path), and each fixed variable equal to the `SliceWith`'s | the packed UIDs compared byte for byte (type, id) | `Invalid`, then `InvalidForSlice(var)`; no other effect on the set |

### 5.6 Not offered

- `MultiPolicySet`: `MultiPolicySet::new` takes `&PolicySet`, so a `SlicedPolicySet` cannot be passed; no
  change to `multi.rs`.
- `reload`: `SlicedPolicySet` has none. To load another compiled policy set, build a new set. `PolicySet::reload` is
  unchanged.
- The decision kind (§4.6; done in §14.2), filtering of templates and links (§4.5), the overlay (`*_with_entities`) and
  `evaluate` on a sliced set, `turbo-memo` memos on a sliced set, a compacted literal arena (§4.7), the
  `pshbol false; setres` stub (§4.1), constant folding of `==` in value position.
- The API offers no way to rebuild a `SlicedPolicySet`, to move it between schemas, or to share it with the
  other set types.

`turbo` and the compiled schema: the sliced constructor does the same schema-id check as `PolicySet::from_bytes`.
Under `turbo` the loaded program runs as it is, with no load-time work added by turbo; slicing is load-time work
of the sliced constructor, which turbo does not call.

### 5.7 Invariants and who enforces them

| invariant | layer | why there |
|---|---|---|
| the output satisfies `wf` | kernel, Verus (`slice_program` ensures `wf(&sp.prog)`) | the VM loop requires `wf` and does not check |
| the run of the output equals the run of the input on matching requests | Lean (`slice_run`, §7.3) | a semantic statement about both programs; Verus has no semantics |
| `keep` is strictly increasing, below `effects.len()`, and `effects'[j] = effects[keep[j]]` | kernel, Verus and Lean | the response indices depend on it |
| a request run on a sliced set matches | kernel `slice_matches` (Verus: no panic; Lean: sound), called by the main crate before any run | it is the hypothesis of the theorem; checking in the kernel lets the Lean theorem prove it instead of taking it from the main crate |
| `fuel` is the original instruction count | main crate, stated (§7.4) | a plain integer copied from the decoded program |
| `ids'[j] = ids[keep[j]]` | main crate, stated (§7.4) | the ids are `String`s of the main crate; not in the kernel |

## 6. Kernel interface

Not public API of the main crate. `cedarx/kernel/src/slice.rs`, exported from `lib.rs`; `--start-from` roots in
`verif/scripts/extract.sh` (`slice_program`, `slice_matches`, `slice_hier_matches`, `exec_prog_f`,
`is_authorized_f`), as the overlay's are.

    pub struct SliceFix { pub principal: bool, pub action: bool, pub resource: bool }
    pub struct Pin { pub hier: bool, pub principal: Vec<u32>, pub action: Vec<u32>, pub resource: Vec<u32> }
    pub enum SliceError { Fused(usize), Slot(usize, u32), Vars(u8), Pin(u8), Size, Internal(usize) }
    pub struct Sliced { pub prog: Program, pub effects: Vec<u8>, pub keep: Vec<u32> }

    /// Passes 1 to 3 of §4.1. `Pin::default()` slices by the UIDs alone (§13).
    pub fn slice_program(p: Program, effects: &Vec<u8>, rq0: &Vec<u8>, vars0: &Vars, pin: &Pin, fx: &SliceFix)
        -> Result<Sliced, SliceError>

    /// 0 if every fixed variable of `rq` equals the one of `rq0`; else 1, 2 or 3 for the first that
    /// differs (principal, action, resource).
    pub fn slice_matches(rq0: &Vec<u8>, vars0: &Vars, rq: &Vec<u8>, vars: &Vars, fx: &SliceFix) -> u8

    /// 0 if the entity of each fixed variable of `rq` has exactly the ancestors of `pin` in `ix`; else 1, 2 or 3.
    pub fn slice_hier_matches(ix: &SortedIndex, rq0: &Vec<u8>, pin: &Pin, rq: &Vec<u8>, vars: &Vars, fx: &SliceFix) -> u8

`slice_matches` compares the UID bytes (`uid_key`, then `key_cmp`, the functions `jmp_act` uses). The
sliced run of a filtered set is `is_authorized_f(sp.prog, fuel, ...)` with `links` empty (`KLinks` with no
template). `slice_program` is not called for a template set (§4.5).

Edge cases the kernel handles: nothing marked beyond pc 0 and `Halt` (the program becomes the one instruction
`Halt`, `nres' = 0`, an empty `res`, and every request is Deny with no policies, which is what the
unsliced set answers for a fixed UID that no policy matches and no policy without `==` exists); a
`jmpact` default `d` equal to a table target; a table whose fixed UID is absent (the default is taken);
a table of `jmpuid Context`; a window whose `pc+3` is outside the program (not rewritten); a window
instruction that is also a jump target (kept if reached, as in `fuse`); the same slot written by several
reachable blocks (class duplicates); `trybeg` handler targets (they are marked as successors of `trybeg`,
so a kept `trybeg` keeps its handler); unreachable code in the input (dropped, which a plain load keeps);
`n` up to the format limit `2^32 - 2` (new positions fit in `u32` because they are at most the old ones).

## 7. Theorems

### 7.1 The idea

Let `P` be the decoded program and `P1` the same program after the in-place rewrite of §4.1. On a matching
request (with a pinned hierarchy, one whose store has the pinned ancestors), `P` and `P1` take the same path with the same stack, slots, error status and handler, except that
`P1` takes one step (`jmp t` or a table jump) where `P` takes four (`ldvar; pshref; eq; jmpfal`) or one
(`jmpuid`/`jmpact`). `P'` is `P1` restricted to a successor-closed set of instructions, with every target and
slot renamed by an order-preserving map. A step of `P1` at a kept instruction is a step of `P'` at its image.
A slot that no kept instruction writes is 0 at the end of every run of `P`, because every instruction `P`
runs on a matching request is one that `P1` runs, and `P1`'s runs stay inside the kept set.

### 7.2 Verus (kernel)

In `slice.rs`, in the style of `fuse` and `fuse_var_eq` (`prog.rs`):

- `slice_program(p, ...)` requires `wf(&p)`. It ensures that `Ok(sp)` implies `wf(&sp.prog)`,
  `sp.prog.lits == p.lits`, `sp.keep.len() == sp.effects.len()`, `sp.effects.len() <= effects.len()`, `keep`
  strictly increasing with every element below `effects.len()`, and `sp.effects[j] == effects[keep[j]]`. Verus also
  proves that no panic or overflow occurs and that the function terminates, for every input that satisfies `wf`.
  The conditions on the other arguments (`effects.len() <= u32::MAX`, a UID at each fixed address of `rq0`, pinned
  ancestors that are UIDs without duplicates) are not preconditions. They are checked at run time and fail with
  `Size`, `Vars` or `Pin`.
- Pass 1 (rewrite and mark). The spec function `rewrite_at_ok(ops0, ops, q, fx)` (opaque) says that
  `ops[q] == ops0[q]`, or that `ops[q] == Jmp(t)` and one of the following holds: (window) `ops0[q..q+4]` is
  `LoadVar(v); PushRef(TAG_UID, _); Eq; JmpFalse(t)` with `v` fixed; (`in` window, §13) `in_single` or `in_set`,
  the window of an `in` test on a fixed variable that ends in `JmpFalse(t)`; (table) `ops0[q]` is
  `JmpAct(tbl, d)` with the action fixed or `JmpUid(v, tbl, d)` with `v` fixed, and `table_target_of(tbl, d, t)`:
  `t` is `d` or the target of an entry of `tbl`; (constant branch, §15) `ops0[q]` and `ops0[q+1]` are `PushBool(c)`
  and `JmpFalse` or `JmpTrue`, and `t` is where the pair goes on for `c` (`fold_to`). The loop invariant is
  `rewrite_at_ok` at every index below `pc`. `lemma_rewrite_wf_at`, in the shape of `lemma_fuse_wf_at`, shows
  `wf_at` for the rewritten program from the height facts of §4.1. `rewrite_at_ok` does not say that the fixed UID
  differs from the literal of the window, nor which entry of the table is taken. The Lean statement gets both from
  the extracted code (`RwAt`, `jmp_act_spec`, §7.3), because Lean does not see Verus facts. The marking itself is
  not specified beyond vector lengths: correctness does not rely on it, because pass 3 checks what it needs.
- Pass 3 (emit). For each marked `k`, `compact_ok` holds: `newpc[k]` is below the output length, the successors of
  `ops1[k]` are marked (`succ_cov`), and either `k` is kept (moved: `hs2[newpc[k]] == hs[k]` and `retarget_rel`
  of the two instructions) or `elided_rel` holds (`ops1[k] == Jmp(t)`, `k < t`, `t` marked, `newpc[t] == newpc[k]`).
  `lemma_compact_wf_at` gives `wf_at` for the output: `newpc` is strictly monotone on kept instructions, so
  `pc < t` implies `newpc pc < newpc t`, and `heights'[newpc t] == heights[t]`. `lemma_elided_hs` shows by
  induction on `len - k` that the image of a marked `k` has the height `hs[k]` (a `jmp` has the height of its
  target, by `wf_at` of `ops1`). `elide_jumps` has only the postcondition `r.len() == reach.len()`.
- `slice_matches`: no panic, and `r <= 3`. That it returns 0 exactly for matching requests is proved in Lean from
  the extracted code (`slice_matches_sound`, `slice_matches_complete`, §7.3).
- `slice_hier_matches`: `r == 0` implies `hier_var_ok` for each fixed variable. `hier_var_ok` says that the
  entity of the request has in the index exactly the pinned ancestors: an entity absent from the index has an empty
  pin, and otherwise the number of its ancestors equals the number of pinned UIDs and each pinned UID is among them
  (`anc_find`).
- `checked_hier_matches` (`actions.rs`, the check on a checked store): `r == 0` implies `checked_var_ok` for
  each fixed variable: `hier_var_ok`, or the UID is the key of an action of the schema with as many ancestors as
  pinned UIDs, each pinned UID among them (`key_in`).
- `exec_prog_f`, `is_authorized_f`: the specs of `exec_prog` and `is_authorized` with `fuel` free.

The verified counts are in [`DESIGN.md`](DESIGN.md) §3.6.

### 7.3 Lean (`CedarxProofs`)

Files: `SliceAbs.lean` (the abstract simulation), `SliceRust.lean` (what the Rust passes return), `SliceLink.lean`
(the sliced program simulates the original), `SliceEnd.lean` (end to end, unchecked and checked, template sets,
the per-request checks) and `SliceDecision.lean` (the decision program, §14.2). `Axioms.lean` guards these
theorems: `rewrite_sim`, `compact_sim`, `slice_program_facts`, `slice_run`, `isAuthorized_drop`,
`end_to_end_sliced`, `end_to_end_sliced_checked`, `end_to_end_sliced_t`, `slice_matches_sound`,
`slice_matches_complete`, `slice_hier_matches_sound` and `end_to_end_sliced_decision`, and
`checked_hier_matches_sound` with its lemmas. Each depends on `propext`, `Classical.choice` and `Quot.sound`
only.

**Abstract simulation** (`SliceAbs.lean`, on `InstrSem.Env` and `ProgSem.pexec`, no Aeneas terms). `pexec n E s` is
`ProgSem.pexec` (`ProgSem.lean:128`) on an environment `E` (program, literals, request, entities) and a state `s`;
`.outOfFuel` is its result when the fuel runs out. `Env.of c req es` is the environment of a compiled program `c`.
Fix a predicate `fx` on variables (the fixed variables), a request `req0`, and a request `req` with
`Agrees fx req0 req`, where

    Agrees fx req0 req := ∀ v, fx v → varUid req v = varUid req0 v

(`SliceEnd.Agrees` is the same for the kernel's `SliceFix`: the principal, the action and the resource of `req` equal
those of `req0` when fixed). `P v u` says that `u` is a pinned ancestor of the fixed variable `v`; without a pinned
hierarchy `P` holds of every UID (`SliceLink.PinP`), so no `in` window is rewritten.

`AbsRewrite fx P req0 E E1` says that `E1` has the literals, request, entities and program size of `E`, and that
for each `i`, `E1.prog[i] = E.prog[i]`, or `E1.prog[i] = .jmp t` and one of the following holds:

- (window) `E.prog[i..i+4] = [.loadVar v, .pushUid l, .eq, .jmpIfFalse t]` (half-open, as everywhere in this
  document), `v` is fixed, and the fixed UID of `v` differs from the UID literal `l`;
- (table) `E.prog[i] = .jmpAct v tbl d`, `v` is fixed, and `actTarget E.lits a0 tbl d = some t` for the fixed UID
  `a0` of `v` (`InstrSem.lean:173`);
- (`in` window) `InWin E i v us t` (`ldvar v`, a push of each UID of `us`, `mkset` if there are several, `mem`,
  `jmpfal t`), `v` is fixed, and no `u ∈ us` is the fixed UID or satisfies `P v u`;
- (constant branch) `E.prog[i] = .pushBool c`, `E.prog[i+1] = j` is a conditional jump, and `foldTo c i j = some t`.

Two theorems.

    pexec_mono:  pexec n E s ≠ .outOfFuel → pexec (n + k) E s = pexec n E s
    rewrite_sim: AbsRewrite fx P req0 E E1 → Agrees fx req0 req → E.req = req →
                 (∀ v a l u, fx v → varUid req v = some a → E.lits[l]? = some (.uid u) → ¬ P v u →
                    u ∉ E.es.ancestorsOrEmpty a) →
                 ∀ n s, pexec n E s ≠ .outOfFuel → pexec n E1 s = pexec n E s

The fourth hypothesis of `rewrite_sim` says that the entity of each fixed variable has no ancestor among the UID
literals outside `P v`. It is what `HierAgrees` gives (`anc_of_hier` in `SliceEnd.lean`), and holds trivially when
`P` is every UID. `pexec_mono` is by induction on `n`. `rewrite_sim` is by strong induction on `n`: where `E1` has
`.jmp t`, `E` takes the four steps of the window (or the one step of the table, or the two steps of a constant-branch pair) to the same pc `t` with
the same stack, slots, handler and error, and `pexec_mono` for `E1` closes the gap between the two fuels. `E1`
needs no more fuel than `E`, which is the statement §4.9 relies on. The window uses `ProgSem.pstep` four times:
`loadVar` pushes the request's UID, `pushUid` pushes the literal's, `eq` of two different UIDs is `false` and
raises no error, `jmpIfFalse` pops it and jumps. The table jump is one step. The hypothesis `≠ .outOfFuel` is
there because `rewrite_sim` is false as an equality at a fuel where `E` runs out and `E1` does not (a window is
four steps in `E` and one in `E1`).

`CompactHyp E1 E' R Z nc rk U keepL nres` says that `E'` is `E1` restricted to the instructions `R`, renumbered
by `nc`, with the result slot `j` of `E1` at position `rk j` of `E'` for the slots `U` that a kept instruction
writes, `keepL` listing them in the order of `E'`. `R` is closed under successors (a `trybeg` handler and a table
target included), and contains pc 0. The instructions of `R` that are not copied form the set `Z`: each is a `jmp`
to a later instruction of `R` with the same image `nc` (§15). `CRel` pairs a state of `E1` at pc `k` with the state
of `E'` at pc `nc k`: same stack and error, the handler mapped through `nc`, `s'.res[j] = s.res[keepL[j]]`, and
`s.res[k] = 0` for the slots outside `U`. `ORel` is the same for outcomes (a fault, an error halt or `outOfFuel`
is unchanged, `done r` is related to `done r'` by the slots).

    compact_sim: CompactHyp E1 E' R Z nc rk U keepL nres → CRel … s s' → pexec n E1 s ≠ .outOfFuel →
                 ORel … (pexec n E1 s) (pexec n E' s')

`compact_sim` is a one-step simulation (`E'` steps exactly when `E1` does) except at an instruction of `Z`: `E1`
takes its `jmp`, `E'` stays where it is, and `pexec_mono'` lifts the result of the shorter run of `E'` to the
longer fuel. The statement is at equal fuel.

**Rust side** (`SliceRust.lean`). The statements are partial correctness (`PS x P`: if `x` returns, its value
satisfies `P`) about the extracted passes, not the Verus postconditions, which Lean does not see.
`slice_program_facts` says that when `slice_program p effects rq0 vars0 pin fx` returns `Ok sp`, there are vectors
`ops1` (the rewritten instructions), `reach`, `used`, `kept`, `newpc` and `rank` with `SliceFacts`:

    RwAt:  ops1[i] = p.ops[i], or ops1[i] = .Jmp t and one of
             WindowOK  (p.ops[i..i+4] = [.LoadVar v, .PushRef TAG_UID a, .Eq, .JmpFalse t], v fixed, the UID at
                        the address of v in rq0 differs from the UID literal a),
             TableOK   (p.ops[i] is a JmpAct or JmpUid on a fixed variable, t the target that jmp_act/jmp_uid
                        return for the fixed UID, by jmp_act_spec and jmp_target_eq),
             InWinOK   (an in window of §13, only with pin.hier), or
             FoldOK    (a PushBool and a conditional jump, §15)
    sp.keep = the marked slots of used, sp.effects[j] = effects[sp.keep[j]], sp.prog.lits = p.lits
    sp.prog.ops = the kept instructions of ops1, retargeted through newpc and rank (retR), with their heights
    EmitOK / ElideOK for every marked instruction (pass 3's closure checks), reach 0 = true

Pass 1's marking is not analyzed beyond `reach`: the closure checks of pass 3 (`EmitOK`, `ElideOK`) are the only
facts about it that the correctness proof uses. The rewrite is analyzed (`RwAt`) because Verus's `rewrite_at_ok`
is not visible to Lean. `uid_at_unique` (`ProgRun.lean:1093`) shows that the UID at an address of a memory is
unique, and `jmp_act_spec` (`JmpAct.lean:375`) with `jmp_target_eq` (`JmpAct.lean:410`) equates the table target
that the Rust code computes with `InstrSem.actTarget`. `SliceLink.rewrite_correct`, in the manner of `fuse_correct`
(`Fuse.lean`), turns `RwAt` and `ProgSim c p la` into `AbsRewrite` and a pairing of the rewritten abstract program
with the rewritten Rust program. `SliceLink.compact_correct` turns the facts about `kept`, `newpc` and `rank` into
`CompactHyp` and `ProgSim c' sp.prog la`, so that `ProgRun.exec_prog_f_correct` applies to `sp.prog`.

    theorem slice_run (hplat) {c : Compiled} {p : prog.Program} {la} (hd : DecOK c p la)
        {rq0 vars0 req0} (hR0 : Pack.ReqR rq0 req0 vars0) {pin Pv} (hpin : pin.hier = true → PinR rq0 pin Pv)
        {effects fx sp} (hsp : slice.slice_program p effects rq0 vars0 pin fx = ok (.Ok sp)) :
      ∃ c' used, c'.lits = c.lits ∧ ProgSim c' sp.prog la ∧ Heights.WfP sp.prog ∧ sp.prog.lits = p.lits ∧
        sp.keep = marks used ∧ sp.effects = sp.keep.map (effects[·]) ∧
        ∀ req es, (∀ v, FixP fx v → varUid req v = varUid req0 v) →
          (∀ v a l u, FixP fx v → varUid req v = some a → c.lits[l]? = some (.uid u) →
             ¬ PinP pin.hier Pv v u → u ∉ es.ancestorsOrEmpty a) →
          ∀ r, ProgSem.pexec c.instrs.size (Env.of c req es) (PState.init effects.length) = .done r →
            ∃ r', ProgSem.pexec c.instrs.size (Env.of c' req es) (PState.init sp.keep.length) = .done r' ∧
              (∀ j < sp.keep.length, r'[j]! = r[sp.keep[j]]!) ∧ (∀ k < effects.length, used[k]! = false → r[k]! = 0)

The proof is `rewrite_sim` at `n = c.instrs.size` (`done r ≠ outOfFuel`), then `compact_sim` at the same `n` from
the initial state, which `compact_init` relates to the initial state of `c'` (all slots 0). The fuel of `c'` is
`c.instrs.size`, the original count, as §4.9 says. The last conjunct is the slot rule of §4.1.

**End to end, unchecked, full program** (`SliceEnd.lean`). `SlicedAuthzPost ps keep req es r` is `AuthzPost`
(`Authz.lean:663`) with the policy at response index `k` read as `kp ps keep k := ps[keep[k]]!`, and
`SlicedOrdered` is the corresponding form of the three id lists:

    SlicedAuthzPost ps keep req es (r, _, …, permits, forbids, erroring) :=
      (∀ f, r = .Err f → f = .OutOfMemory) ∧
      (∀ allow, r = .Ok allow →
        (allow = true ↔ (isAuthorized req es ps).decision = .allow) ∧
        (isAuthorized req es ps).determiningPolicies =
          Set.make ((if allow then permits else forbids).val.map (fun k => (kp ps keep k).id)) ∧
        (isAuthorized req es ps).erroringPolicies = Set.make (erroring.val.map (fun x => (kp ps keep x.1).id)) ∧
        (∀ x ∈ erroring.val, evaluate (kp ps keep x.1).toExpr req es = .error (toCedarError x.2)))

    SlicedOrdered ps keep req es r := ∀ allow, r.1 = .Ok allow →
      r.permits.map (fun k => (kp ps keep k).id) = ps.filterMap (satisfiedWithEffect .permit · req es) ∧
      r.forbids.map (fun k => (kp ps keep k).id) = ps.filterMap (satisfiedWithEffect .forbid · req es) ∧
      r.erroring.map (fun x => (kp ps keep x.1).id) = ps.filterMap (errored · req es)

    def LoadSliceProg (sp : slice.Sliced) (q : prog.Program) : Prop := q = sp.prog ∨ fuse_program sp.prog = ok q

    theorem end_to_end_sliced (hplat : System.Platform.numBits = 64)
        {schema ps md bytes} (hc : Cedarc.compilePolicySetEncoded ps schema .full md = .ok bytes)
        (v) (hv : v.val.map toU8 = bytes.data.toList)
        {kps} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
        {fx rq0 vars0 req0 pin Pv} (hreq0 : MainCrateSliceRequest req0 rq0 vars0 pin Pv)
        {sp} (hsp : slice.slice_program kps.prog kps.effects rq0 vars0 pin fx = Result.ok (.Ok sp))
        {fp} (hload : LoadSliceProg sp fp) {fuel : Std.Usize} (hfuel : fuel.val = kps.prog.ops.length)
        {req es env} (hmem : env ∈ schema.environments) (hwf : InstanceOfWellFormedEnvironment req es env)
        (hin : InputsCanonical req es) (htr : es.Transitive)
        (hagree : Agrees fx req0 req) (hhier : pin.hier = true → HierAgrees fx Pv req es)
        {rq vars} (hreq : MainCrateRequest req rq vars) {bf fe ix} (hstore : MainCrateStore es bf fe)
        (hix : build_index.build_index fe = Result.ok (.Ok ix)) :
        kps.kind = cepa.KIND_FULL ∧
        (∀ lx wk stack refs fields res tres permits forbids erroring,
          authz.is_authorized_f Index.EI fp fuel kps.links lx sp.effects bf rq vars ix
              wk stack refs fields res tres permits forbids erroring ⦃ r =>
            SlicedAuthzPost ps sp.keep req es r ∧ SlicedOrdered ps sp.keep req es r ⦄)

`MainCrateSliceRequest req0 rq0 vars0 pin Pv` says that the main crate packed the fixed request as
`MainCrateRequest` does and then the pinned ancestors `Pv v` of each variable, in the order principal, action,
resource, into the same buffer (`SliceWithHierarchy::pack`); with `pin.hier` false and no ancestors it is
`MainCrateRequest` (`MainCrateSliceRequest.of_request`, the case of `SliceWith`). `es.Transitive` (`htr`) is a
hypothesis of the theorem, as of every end-to-end theorem. The theorem says nothing about a request that does
not match, and, with a pinned hierarchy, nothing about a store whose ancestors differ from the pinned ones.
`kps.links` is the decoded `KLinks`, which has no template here (§4.5).

The proof takes `ps' := keptPs ps used`, the policies at the kept slots. `slice_run` and `LinksEnd.mainFull_prun`
give the slots of the sliced run as the statuses of `ps'`. `progRun_sliced` gives `FullProgOK_f` for `fp` at
`m = |c|` and `F = fuel` (`hm` from `hfuel`). `Authz.is_authorized_run_f` gives the post-condition for `ps'`, and
`sliced_of_run` turns it into `SlicedAuthzPost` and `SlicedOrdered` for `ps`. That step needs one lemma,
`isAuthorized_drop`: if every policy of `ps` not in `ps'` has status 0 under `req es` (neither satisfied nor
erroring; `slice_run`'s last conjunct), then `isAuthorized req es ps'` and `isAuthorized req es ps` have the same
decision, determining policies and erroring policies, and the `filterMap` lists are equal.

    theorem slice_matches_sound (hplat) (hreq0 : MainCrateRequest req0 rq0 vars0) (hreq : MainCrateRequest req rq vars) :
        slice.slice_matches rq0 vars0 rq vars fx ⦃ r => r = 0#u8 → Agrees fx req0 req ⦄

    theorem slice_matches_complete (hplat) (hreq0 : MainCrateRequest req0 rq0 vars0) (hreq : MainCrateRequest req rq vars) :
        slice.slice_matches rq0 vars0 rq vars fx ⦃ r => Agrees fx req0 req → r = 0#u8 ⦄

Both use `Pack.ReqR` and `uid_at_unique`. Completeness is needed because the API contract (§5.4) is that every
matching request is answered: a matching request that is refused would break it.

    theorem slice_hier_matches_sound (hplat) (hreq0 : MainCrateSliceRequest req0 rq0 vars0 pin Pv)
        (hsp : slice.slice_program p effects rq0 vars0 pin fx = Result.ok (.Ok sp))
        (hreq : MainCrateRequest req rq vars) (hrel : IndexBuild.KRel fe es ds addrs us) (htr : es.Transitive)
        (hix : build_index.build_index fe = Result.ok (.Ok ix))
        (h : slice.slice_hier_matches ix rq0 pin rq vars fx = Result.ok 0#u8) : HierAgrees fx Pv req es

On the store that `build_index` returned for closed entities, a result 0 implies that the entity of each fixed
variable of the request has in `es` exactly the pinned ancestors. Completeness of `slice_hier_matches` is not
proved.

**Checked path** (`SliceEnd.lean`). `end_to_end_sliced_checked` takes the hypotheses of `end_to_end_checked`
(`CheckedEndToEnd.lean`: `hc`, `hv`, `hdec`, `hsc`, `hsv`, `hsdec`, `hcs`, `hin`, `hanc`, `htr`, `hreq`, `hstore`,
`hix0`, `hchk : actions.check_store ks bf ix0 = Result.ok (.Ok empty, bf', ix)`, `e1 e2 e3`, `hcr`, `hnb`, `hlen`) and those of `end_to_end_sliced` that are about the slice (`hreq0`, `hsp`, `hload`,
`hfuel`), with `hmatch : slice.slice_matches rq0 vars0 rq vars fx = Result.ok 0#u8` and
`hmatchH : pin.hier = true → actions.checked_hier_matches ks ix rq0 pin rq vars fx = Result.ok 0#u8` in place of
`hmem`, `hwf`, `hagree` and `hhier`:

    theorem end_to_end_sliced_checked … (hmatch …) (hmatchH …) … :
        kps.kind = cepa.KIND_FULL ∧
        (∀ lx wk stack refs fields res tres permits forbids erroring,
          authz.is_authorized_f (WithActions.WAI Index.EI) fp fuel kps.links lx sp.effects bf' rq vars
              ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres permits forbids erroring ⦃ r =>
            SlicedAuthzPost ps sp.keep req (addActions cs es) r ∧
            SlicedOrdered ps sp.keep req (addActions cs es) r ⦄)

The run is on the checked store (`WithActions` over the index that `check_store` returns) and the response is
Cedar's on `addActions cs es`, as in `end_to_end_checked`: the entities of `es` with the ancestors of their action
entities closed over the schema's action hierarchy, and with the schema's actions they lack. The index that
`check_store` returns holds no action entity of the schema; it holds `dropActions cs es`, and
`insertActions cs (dropActions cs es)` is `addActions cs es` (`check_store_sound`). `checked_hier_matches`
compares the pins of a UID that is an action of the schema with the action's ancestors in the schema, and those
of any other UID with its ancestors in the index; `checked_hier_matches_sound` gives `HierAgrees` on
`insertActions cs es'`, where `es'` are the entities that the index holds. On the checked store `es'` is
`dropActions cs es`, so this is `HierAgrees` on `addActions cs es`.
It is built from `end_to_end_sliced`, with `Agrees` from `slice_matches_sound` and `HierAgrees` from
`checked_hier_matches_sound`, and from the schema-check theorems (`check_request_sound`, `check_store_sound`)
the way `end_to_end_checked` is built from `end_to_end`: the checks give `InstanceOfWellFormedEnvironment` and
`hin`, which `end_to_end_sliced` needs in place of `hmem` and `hwf`. The theorem does not say in which order the
main crate runs the checks (the schema check first, then `slice_matches`, §5.4): the kernel does not sequence
them. The order is in the main crate and in the differential tests. The statement covers the case where all of
them pass.

**Template sets** (§4.5). The program, links and effects are those of `end_to_end_t` unchanged, so no `Agrees`
hypothesis is needed: the statement holds for every request, and the run-time check only decides which requests
the API accepts.

    theorem end_to_end_sliced_t  (the hypotheses of end_to_end_t, up to hix) {fuel : Std.Usize}
        (hfuel : fuel.val = fp.ops.length) :
        kps.kind = cepa.KIND_FULL ∧ ∃ lps, inp.linked = .ok lps ∧
        (∀ wk stack refs fields res tres permits forbids erroring,
          authz.is_authorized_f Index.EI fp fuel flk lx kps.effects bf rq vars ix wk stack refs fields res
            tres permits forbids erroring ⦃ (the postcondition of end_to_end_t, with (inp.statics ++ lps)) ⦄)

with `hload : LoadProg kps.prog fp`. The fuel is `fp.ops.length`, which equals `kps.prog.ops.length` because
`fuse_program` keeps the length (§4.9). The theorem is `end_to_end_t` and `is_authorized_eq_f`
(`is_authorized = is_authorized_f … (Vec.len p.ops)`). A sliced template set therefore answers a matching request
with the unsliced response, and, as the API rejects the other requests, no other request is answered. The
decision kind has its own theorem (§14.2).

**Not covered by a theorem**: filtering of templates (§4.5), `MultiPolicySet` and `reload` (not offered), the
overlay on a sliced set (not offered), the protobuf loader variant (`end_to_end_proto`), completeness of
`slice_hier_matches` and `checked_hier_matches`, and the order of the two request checks in the checked path (main crate, tested).

### 7.4 What is trusted

Stated in the docstrings of the theorems and in [`DESIGN.md`](DESIGN.md) §3.5. The main crate is not translated,
so each item is a fact about it that the theorems take as an argument (a main-crate hypothesis,
[`DESIGN.md` Definition 4](DESIGN.md#def-main-crate)), not something they prove:

1. `ids`, `fuel`, `keep`: the main crate computes `ids'[j] = ids[keep[j]]` and `fuel = |kps.prog.ops|`
   and stores `keep` as `slice_program` returned it.
2. `effects` and `prog`: the main crate replaces `table.effects` by `sp.effects` and `table.prog` by `sp.prog`
   (or `fuse_program sp.prog`), and passes them to the unchanged tail of `load`. The theorem's `hload :
   LoadSliceProg sp fp` and the `sp.effects` argument of `is_authorized_f` are choices of the main crate, as `fp` and
   `kps.effects` are for `end_to_end`.
3. The template branch: the main crate tests `table.links.templates.is_empty()` and calls `slice_program` only if
   the set has no template. Slicing a template set would shift the link indices (§4.5)
   and no theorem covers it. A template set takes the unfiltered branch (`end_to_end_sliced_t`).
4. `NO_LINKS`: a sliced set runs with an empty `KLinks`. This is correct because a sliced set has no
   templates, by item 3. It is a trusted fact next to the existing one that `kps.links` is passed on
   unchanged.
5. `SliceFix` flags: the main crate derives `fx` from the `SliceWith`, and passes the same `fx`, `pin` and the same
   packed fixed request `rq0`, `vars0` to `slice_program`, `slice_matches` and `slice_hier_matches` (or
   `checked_hier_matches` on a checked store). The theorems
   use one `fx` and one `pin` for all of them (`hsp`, `hmatch`, `hmatchH`); nothing checks that the calls got the
   same ones.
6. The main crate packs the fixed UIDs and the pinned ancestors; `MainCrateSliceRequest req0 rq0 vars0 pin Pv` is
   the hypothesis for them, of the same kind as `MainCrateRequest`. It removes duplicates from the pinned
   ancestors before packing (§13.3).
7. The main crate calls `slice_matches` on every request path of a sliced set (the two entry points of §5.3), and
   `slice_hier_matches` (`checked_hier_matches` on a checked store) too for a set with a pinned hierarchy. It returns `AuthzError::InvalidForSlice` or
   `InvalidHierarchyForSlice` on a nonzero result (the call is in the main crate; the functions are proved), and
   does it after the schema check on the checked path.
8. The conversion of the kernel's lists into `Response` is tested, not proved.

The theorems of §7.3 use no axiom beyond the three of Lean and no `sorry`, and not the model of `Vec::truncate` in
`FunsExternal.lean`.

### 7.5 Size

The five `Slice*.lean` files are 5,100 lines: `SliceAbs` 813, `SliceRust` 1,839, `SliceLink` 1,143, `SliceEnd`
1,115 and `SliceDecision` 190. `kernel/src/slice.rs` is 2,803 lines with its unit tests, specifications and
lemmas.

## 8. Main crate (`cedarx/src`)

Where the code is:

- `slice.rs`: `SliceWith`, `SliceVar`, `SlicingError`, the packing of the fixed request,
  `UncheckedSlicedPolicySet`, `SlicedPolicySet`, `SlicedSession`, the sliced `is_authorized_hinted`.
- `authz.rs`: `UncheckedPolicySet::load` is split into `check_kind` and `finish` (§5.3), both `pub(crate)`, with
  no change in behavior; the accessor `pub(crate) fn prog(&self)`; `hinted` is `pub(crate)`; the variants
  `AuthzError::InvalidForSlice` and `InvalidHierarchyForSlice`. No field is made visible, and
  `is_authorized_hinted` stays private (the table of §5.3).
- `vm.rs` and `multi.rs` have no slicing code. `lib.rs` exports the types.
- Kernel: `exec.rs` and `authz.rs` (`exec_prog_f`, `is_authorized_f`, §4.9), `slice.rs`, `lib.rs`.

The sliced constructor: `SlicingError::Empty` if the `SliceWith` is empty, before any decoding; decode;
`check_kind` (the existing message for a compiled policy set of kind decision); if the compiled policy set has templates, `keep` is `None`
(`original_index(i) = i`), nothing is sliced and `fuel` is the program's length; otherwise pack the fixed request (a `Request`
with the fixed UIDs, an empty context, and for an unfixed variable a placeholder UID that the flags make
unread), call `slice_program`, replace `table.prog`, `table.effects` and `table.ids` (filtered through
`keep`), set `fuel` to the original instruction count; then `finish` (which fuses if `optims`).

## 9. Tests

Kernel unit tests (`cedarx/kernel/src/slice.rs`, 18 tests): a principal window dropped, the effects following
the kept slots, an action table, a handler kept with its `trybeg`, a fused input (`Fused`), a slot beyond `nres`
(`Slot`), a fixed variable that is not a UID (`Vars`), `slice_matches` on each variable, a program that keeps
nothing but the jumps, the constant branches and the jump elision of §15 (`constant_branches_are_folded`,
`jump_over_kept_code_is_copied`, `chain_of_jumps_is_elided`, `handler_that_is_a_jump`,
`table_entry_that_is_a_jump`), and the pinned hierarchy of §13 (`in_windows_under_a_pin`,
`default_pin_keeps_in_windows`, `pin_must_hold_distinct_uids`, `hierarchy_matches_each_case`).

Differential tests (`cedarx-integration/tests/slice.rs`, features `cedar` and `internals`, 29 tests). The first
eight run a grid of requests on the unsliced and the sliced set, checked and unchecked, `from_bytes` with and without `optimize`, for
each of the seven non-empty subsets of {principal, action, resource}, and compares the responses through
`original_index`; a request that differs in a fixed variable must return `InvalidForSlice` with the first
differing variable and change nothing:

- `few_pinned_no_dispatch`, `many_pinned_with_dispatch`, `pinned_only_with_dispatch`: sets without and with
  `jmpuid` dispatch.
- `slicing_removes_policies_and_instructions`, `slices_to_no_policy`: the pinned policies of other UIDs and
  their instructions are dropped; a UID no policy is pinned to keeps an empty program and every request is a
  deny.
- `templates_unfiltered`: a set with templates is loaded unfiltered, with the same responses and indices, and
  the same check of the requests.
- `errors`: a compiled policy set of kind decision (`SlicingError::Load`), an empty `SliceWith` (`Empty`), and the other errors.
- `fixtures`: the fixtures of the repository (`benches/*`, with generated links for their templates), every
  non-empty subset of the variables fixed to those of one of their first requests.

The other tests cover the pinned hierarchy (`hierarchy_*`, §13), the additions of §14.1 (`from_vec_same_as_from_bytes`,
`report_counts`, `from_store_matches_closure`, `check_store_tests`, `policy_original_matches_policy`), the decision
program (`decision_*`, §14.2) and the elision (`no_jmp_to_the_next_instruction_after_the_slice`,
`elision_keeps_handlers_and_dispatch`, §15). `cedarx-integration/tests/slice_peak.rs` measures the loading peak
(§14.1).

The existing tests of `from_bytes` run unchanged against the split `load`. The large set (1368 policies) runs in the
example, not in `cargo test`.

## 10. The benchmark

`cedarx-integration/examples/slice_bench.rs` (feature `internals`, which exposes the unchecked types it uses). It
generates a synthetic policy set from a seeded xorshift (`fixture::Rng`), builds the policies and the schema with
cedar-policy, and compiles the full-kind compiled policy set with the `cedarc` library (`compile_bytes`).

The benchmark models a host that serves one principal of a set of 1368 policies, all `principal == User::"..."`,
with 70 to 80 policies per principal. The generator chooses the rest of the shape as follows:

| parameter | choice | reason |
|---|---|---|
| distinct principals | 18, with 72 and 80 policies alternating | 9 × 72 + 9 × 80 = 1368 and every principal has 70 to 80 policies |
| action scope | 60% one `action == a`, 20% `in` of two, 20% `in` of three, from 8 actions | an access-grant service names actions; both forms exercise `jmpact` and the class duplication |
| resource scope | 45% `resource in Folder::"f"` (60 folders), 30% `resource == Doc::"d"` (400 documents), 25% none | grants to a folder, to a document, or to everything |
| conditions | 35% none, 25% `context.mfa`, 20% `resource is Doc && resource.classification != "secret"`, 20% an hour window on `context.hour` | covers no handler (value form), an attribute read, and a context read |
| effect | 10% forbid | a few denials |
| order | shuffled, so the principals interleave in the header | a compiled policy set is not sorted by principal |

On a set of this shape the compiler emits 8 `jmpuid` tables and 1937 windows (§2). The
example also runs, as
sensitivity rows, a set with no resource scope and a set with 6 principals (3 times the policies per principal);
the numbers reported for the use case are the 18-principal set.

Setup: schema with `User in [Group]`, `Folder in [Folder]`, `Doc in [Folder]`, 8 actions applying to `User`,
`Doc` and `Folder`, context `{mfa: Bool, hour: Long}`; entities: 18 users in 3 groups, a 3-level tree of 60
folders, 400 documents; requests: 2000, for the fixed principal, random action, resource and context.

Measured, for the unsliced set (`from_bytes`, `from_bytes_with`) and the sets sliced for
(a) one principal, (b) principal and action, (c) action alone, (d) resource alone, (e) a principal absent from
the set:

- the program: instructions, `lits` bytes, slots, policies kept, and the decoded program's bytes
  (`size_of::<Op>() * ops + 4 * ops + lits + payloads`);
- the live heap after the load and the peak during it, from a counting allocator over `System` that is off
  while times are measured, and the RSS before and after `malloc_trim(0)` with the set alive, as
  `examples/memory.rs` measures them;
- load time: 100 loads of the same bytes, both paths and both `optims` settings, pinned core;
- per-request time: over 2000 requests, on the full program, through the unchecked entry points
  (`UncheckedPolicySet` and `UncheckedSlicedPolicySet` with a `Vm`), pinned core, one thread.

## 11. Results and the existing paths

### 11.1 Results

`examples/slice_bench.rs` (§10), release build, pinned to one core of an AMD EPYC 9R14, 100 loads and 2000
requests per row, one run. KB is 1000 bytes. "Program" is
`size_of::<Op>() * ops + 4 * ops + arena`, without the heap payloads of the instructions. "Live" is the heap
after `from_bytes` with the set alive, from a counting allocator over `System`, as `examples/memory.rs`
measures it: it includes the program, the policy ids, the effects and the `PolicyInfo` of each policy. "Peak"
is the high-water mark during the load. "RSS" is the change of `VmRSS` across the load after `malloc_trim(0)`,
with the set alive. Times are medians of 100 loads and, for requests, the best of three passes over 2000
requests on the unchecked path with one reused `Vm` and `Response`.

The use case: 1368 policies, all `principal == User::"..."`, 18 principals of 72 or 80 policies, 8 actions,
the scopes and conditions of §10. The compiled policy set is 163,743 bytes. Before each timing, the sliced and the
unsliced set answered the 2000 requests with the same decision, determining and erroring policies (through
`original_index`), and the decision was also checked against cedar-policy's authorizer.

| set | policies | instructions | program | live heap | RSS after trim | peak during load | load, `from_bytes` | request, sliced | request, unsliced set, same requests |
|---|---|---|---|---|---|---|---|---|---|
| unsliced | 1368 | 33119 | 1,462,944 B | 1533.2 KB | 1496 KB | 1691.7 KB | 559 µs | | |
| principal `u1` (80 policies) | 80 | 1933 | 90,760 B (6.2%) | 95.3 KB (6.2%) | 136 KB | 1811.8 KB | 716 µs | 1073 ns | 1359 ns |
| principal `u0` (72 policies) | 72 | 1928 | 90,540 B | 94.7 KB (6.2%) | 108 KB | 1811.6 KB | 718 µs | 1088 ns | 1354 ns |
| principal `u1`, action `read` | 16 | 219 | 15,344 B | 16.3 KB (1.1%) | 12 KB | 1737.3 KB | 685 µs | 868 ns | 1167 ns |
| action `read` | 290 | 4307 | 195,216 B | 210.5 KB (13.7%) | 200 KB | 1919.9 KB | 756 µs | 1150 ns | 1398 ns |
| resource `Doc::"d7"` | 1280 | 27506 | 1,215,972 B | 1285.6 KB (83.9%) | 1244 KB | 2948.4 KB | 1110 µs | 1152 ns | 1300 ns |
| principal not in the set | 0 | 2 | 5,796 B | 6.0 KB (0.4%) | 0 KB | 1726.2 KB | 679 µs | 60 ns | 270 ns |

The requests of a row fix the same variables as the row's `SliceWith` and draw the others at random, so the
last two columns run the same 2000 requests on the sliced and on the unsliced set. The percentages are of the
unsliced set's live heap.

Sensitivity (two further rows that the example prints): with no resource scope the unsliced set holds 24308
instructions and 1140.4 KB; slicing to `u1` leaves 1458 instructions and 69.1 KB (6.1%); to `u1` and `read`,
183 instructions and 9.5 KB (0.8%). With 6 principals of 228 policies each, slicing to one leaves 5568
instructions and 262.7 KB (17.7% of 1483.0 KB), and the request takes 2972 ns against 3412 ns.

What the numbers show.

1. Fixing the principal leaves 80 of 1368 policies and 6.2% of the live heap (95.3 KB of 1533.2 KB). The
   fraction is close to the 80/1368 = 5.8% of the policies. The sliced set keeps the whole literal arena
   (5708 B, 6.3% of its program), the policy ids and the 32-byte `PolicyInfo` of the 80 policies it keeps.
2. The live heap after the load is what a long-running host keeps. During the load the program is decoded in
   full before it is cut, so the peak is 7.1% above the unsliced load's (1811.8 KB against 1691.7 KB). The vector
   `kept` of `n` bytes, which the jump elision of §15 needs during the slice, is part of it.
   The process's RSS after `malloc_trim(0)` shows the retained part (136 KB against 1496 KB); without the trim
   it stays near the peak, since the freed pages are not returned to the system. A host that needs the
   peak lower must decode in pieces, which the sliced load does not do (§4.8).
3. Loading costs more than the unsliced load: 716 µs against 559 µs (+28%) for `from_bytes` on this set. The
   sliced load adds the three passes of §4.1 (the elision of §15 adds a backward scan of the instructions and a
   vector of `n` bytes) and the filtering of the policy table. Load time is not the goal.
4. Requests on the sliced set are 20% to 21% faster when the principal is fixed (1073 against 1359 ns for
   `u1`), 18% when only the action is fixed and 11% for the resource. The unsliced program still runs the
   `jmpuid` dispatch or the scope test of the pinned blocks. With the principal absent from the set the
   sliced program is 2 instructions and a request takes 60 ns.
5. Fixing the action alone keeps 13.7% of the heap; fixing the resource alone keeps 83.9%. Every
   resource-pinned policy here is also principal-pinned, so its resource test is the second, inline test of
   a block that starts with the principal test (§2), and the block is not skipped.

The sliced run path uses `is_authorized_f` with the same buffers as the unsliced one, so it allocates the same.

### 11.2 Existing paths

The shared code the slice touches is the kernel's `exec_prog_f` and `is_authorized_f` (copies, §4.9) and the
split of `UncheckedPolicySet::load` (cold). No entry point of `UncheckedPolicySet`, `PolicySet`, `Session`, `Vm`
or `MultiPolicySet` has slicing code, and `exec_prog` and `is_authorized` keep their own bodies. The `_f` functions
are copies, not functions that `exec_prog` and `is_authorized` call, so the unsliced path has no extra call or
argument. The tables of [`DESIGN.md`](DESIGN.md) §6 do not use sliced sets.

## 12. What is not covered

- Filtering the static part of a template set. It shifts the link indices and needs changes in the proofs of
  `LinksRun.lean` (§4.5).
- The `pshbol false; setres` stub and `==` tests in value position (§4.1), and a compacted literal arena
  (§4.7): each would make the sliced set smaller.
- A sliced set does not use the `turbo-memo` memos (speed only).
- The overlay on a sliced set, and dropping the policy table of a decision set.

## 13. `in` scopes and `SliceWithHierarchy`

`SliceWithHierarchy` slices `in` tests. It pins, for each fixed entity, its transitive closure of ancestors
and no more. §13.1 records what the compiler emits for `in`; §13.2 the decisions; §13.3 the details of the
implementation.

### 13.1 What compiled programs look like for `in`

Compiling small sets with the Rust `cedarc` (`cedarc --full`) and printing the decoded ops with
`cedarx_kernel::decode_policy_set` shows the following. The schema is that of
`cedarx-integration/tests/slice.rs` plus action groups (`view in [read]`, `edit in [all, write]`). `in` compiles to
the instruction `Op::In` (`in`), which pops two cells and pushes one.

(a) Window shapes. With `L` the next policy's block:

| source | ops |
|---|---|
| `principal in Group::"g"` or `resource in Group::"g"`, with more tests after it (scope or `when`) | `LoadVar v; PushRef(UID, G); In; JmpFalse L` |
| the same, as the only test of the policy | `LoadVar v; PushRef(UID, G); In; SetRes k` (value form: no jump) |
| `resource in [A, B]` in a `when` (a scope cannot have a set for principal or resource) | `LoadVar v; PushRef(UID, A); PushRef(UID, B); MkSet(2); In; JmpFalse L`; with one element `MkSet(1)` |
| `in` as the left side of `\|\|` | `LoadVar v; PushRef; In; JmpTrue M`, and the right side inline |
| `in` as an operand of `&&` after a test that can fail | `...; In; Jmp M`: the test is a value |
| `principal in resource` (both variables) | no window: the one-policy dump is `Halt` alone, so the compiler removed the test |

The four-op window is the shape of the `==` window with `In` in place of `Eq` (§2). The skip form and the
value form both occur, as for `==`: the jump forms (`In; JmpFalse L`) have a branch to rewrite, the
value form (`In; SetRes k`) has none, and as for `==` it is left as it is. An `in` whose test result is
used as a value, `JmpTrue` and `Jmp M` above, is also left as it is.

(b) The set form. `in [..]` leaves `Op::In` with a `TAG_SET` right operand reachable: `op_in` takes its
`c2.tag == TAG_SET` branch (a UID equal to an element, or an ancestor equal to an element). The window has
`n` `PushRef` instructions, then `MkSet(n)`, so its length is `n + 4` and not fixed.

(c) Action. A scope `action in Action::"read"` and `action in [..]` are settled by the class dispatch:
`JmpAct tbl d` (one entry per class that the schema derives from the action groups: `a_in` gave two entries,
`read` and `view`), or a constant `PushBool true` when every action of the schema satisfies the test (`a_set`).
No `LoadVar action` window remains for a scope test, and the existing rewrite of `JmpAct` already removes
the blocks of the other classes. A test on `action` in a `when` is not settled: `when { action in
Action::"all" }` and `when { action in [Action::"edit", Action::"view"] }` leave `LoadVar action;
PushRef; In; JmpFalse L` and the set form. `op_in` evaluates these by `ents.entity` on the action's UID and
`ents.is_ancestor`, so the result depends on the action entity's ancestors in the store of the request.
So `action in` needs the request-time ancestor check for body tests, by the same mechanism as principal and
resource. Scope tests do not need it, but the kernel cannot tell from the pin which kind of test the program has,
so the check runs for a pinned action too.

(d) Dispatch. `jmpuid` and `jmpact` are as in §2 and are not affected. `in` never appears in a table.

### 13.2 Design

1. Rewrite rule. A window `LoadVar v; PushRef(UID, G); In; JmpFalse t` (or the set form with elements
   `G1 .. Gn`) with `v` fixed to `u` and the pinned ancestors `A(u)`, becomes `Jmp t` when no `Gi` equals
   `u` and no `Gi` is in `A(u)`. This is what `op_in` computes with the store's entity of `u` when the store's
   ancestors are `A(u)`: `uid_eq` first, then `is_ancestor`. When some `Gi` is `u` or in `A(u)` the test is
   true and the window is left as it is (as §4.4 does for an `==` that holds). The value form and the
   `JmpTrue`/`Jmp` forms are not rewritten.
2. API. `SliceWithHierarchy` holds, for each fixed variable, its UID and the full list of its ancestors (the
   transitive closure; not its descendants), the pinned hierarchy of [Definition 4](#def-hier). `SliceWith` never
   reads the store's ancestors, and `in` windows stay under it. An empty closure is a claim ("this entity has no
   ancestors"), so there is no conversion from `SliceWith`.
3. Where the request's ancestors come from. `SlicedSession` and `SlicedPolicySet::is_authorized` receive
   a prebuilt `Store` and no overlay (§5.6), so the check reads `store.index` (`SortedIndex`).
4. The check. The kernel function `slice_hier_matches(ix, rq0, pin, rq, vars, fx)` takes `&SortedIndex`
   (so it is verified by Verus and translated by Aeneas). For each fixed variable it finds the entity of the
   request's UID (`ix.entity`, as `op_in` does), compares the number of its ancestors
   (`anc_start[id+1] - anc_start[id]`) with the number of pinned ancestors, and `anc_find`s each pinned
   ancestor. Cost: O(k log n) for k pinned ancestors, once per fixed variable and request. The check compares
   the full closure, not only the groups that the program tests (by design). It is stricter than
   necessary, because the sliced program tests a subset; that is the contract. The pinned list must have no
   duplicates (a list with a duplicate would pass the count test for a different set); `slice_program` returns
   `SliceError::Pin(v)` for a duplicate, and the main crate removes duplicates before packing.
5. Absent entity. `op_in` returns false for an entity that is not in the store (`entity` is `None`: no entry
   or no data), the same as for an entity with no ancestors. An absent entity and an empty closure are the same
   case: a request whose store lacks the fixed entity matches a pin with no ancestors, and any other pin gives
   the mismatch error (missing ancestors). No error is added for absence.
6. Errors. `AuthzError::InvalidHierarchyForSlice(SliceVar)` is distinct from `InvalidForSlice(SliceVar)`
   (`AuthzError` is `non_exhaustive`). The UID check runs first; the hierarchy check runs only when the UIDs
   match, and names the first fixed variable (principal, action, resource) whose closure differs. In the
   kernel `slice_hier_matches` returns 0, or 1, 2, 3 as `slice_matches` does.
7. Action. §13.1 (c): a hierarchy pin for the action is checked at request time like the others, because a
   body test `action in G` is evaluated against the store. The scope tests need no check, which does not
   change the rule.
8. Theorem hypotheses. As in §7, plus `HierAgrees` (`hhier` in the theorems of §7.3): the ancestor set of each
   fixed entity in the request's store equals the pinned set. The entities are closed (`htr`,
   [`DESIGN.md` Definition 11](DESIGN.md#def-closed)). The sliced set's behavior on a request that does not
   conform to the schema may differ from the unsliced set's (the rewrite assumes the operand of `in` is a UID,
   which the schema guarantees for the principal, action and resource).
9. Kernel interface. `slice_program` takes a `Pin`: a flag `hier` and one `Vec<u32>` of addresses in the
   fixed request's arena per variable. `Pin::default()` (`hier` false) reproduces the result without hierarchy exactly,
   and `SliceWith` passes it. The flag is needed because, with `hier` true, an empty list is the claim
   "no ancestors" and drops every `in` window on that variable whose group is not the fixed UID. `window_at` handles the
   `==` window and `in_window_at` the `in` window, whose length is not fixed.
   `rewrite_at_ok` has a disjunct for it, and `lemma_rewrite_wf_at` needs the `wf_at` of all the
   instructions of the window, so it takes `wf_at` of every instruction of the program.

### 13.3 Details of the implementation

- `Pin` has the flag `hier` (item 9); `SliceWith` passes `Pin::default()`, so the hierarchy check is not run for it.
- `slice_hier_matches` has no `vars0` argument and does not read `pin.hier`.
- `SliceWithHierarchy` keeps ancestors in a `BTreeSet`, so duplicates collapse before packing; `SliceError::Pin`
  remains for a hand-built `Pin`.
- Loops in `in_window_at`, `check_pin_list` and `hier_var_matches` are in `ref_run`, `pin_dup` and
  `ancs_have`, because Aeneas rejects early returns and breaks out of nested loops.
- The Lean statements: `end_to_end_sliced` takes `MainCrateSliceRequest` and `hhier`; the checked version takes
  `hmatchH`. `slice_hier_matches_sound` is proved; completeness is not. `CedarxProofs/Axioms.lean` has one
  `#print axioms` guard for it and no axiom.
- The compiler names policies `policyN` by index, so a test can tell that a policy was dropped only by `len()`.
  In the test set a policy is dropped only when the `in` is followed by another test; a scope-only `in` is a
  value and is kept.
- No shared path is changed (`exec.rs`, `index.rs`, `PolicySet`).

## 14. API additions and the decision program

This section describes the main-crate additions that serve a long-running host and the slicing of decision
programs.

### 14.1 Main-crate additions (no proof)

| addition | what it does |
|---|---|
| `from_vec` on `UncheckedSlicedPolicySet`, `SlicedPolicySet`, and the decision sets; `from_vec` and `from_vec_with` on `UncheckedPolicySet` and `PolicySet` | Take the compiled policy set as an owned `Vec<u8>`. The kernel's `decode_policy_set` takes a `&Vec<u8>`, so the `from_bytes` loaders copy their slice once for the decoder and drop the copy after the decode. The `from_vec` loaders do not make it. `from_bytes` is as before. No `reload` variant. |
| `SliceReport` (`report()` on every sliced set) | `artifact_policies`, `kept`, `dropped`, `dropped_ids`, `artifact_ops`, `ops`, `filtered`. The counts are always filled. `dropped_ids` is `Some` only if the `SliceWith` or `SliceWithHierarchy` was built with `report_dropped_ids()`; it holds the ids in the header of the compiled policy set order and costs one `String` per dropped policy during the load. `filtered` is false for a set with templates. |
| `check_store` on `SlicedPolicySet` (takes a `Store`) and the unchecked sets (take an `UncheckedStore`) | The check of a request against the pinned ancestors, without a request: `slice_hier_matches` with the fixed request against itself. It returns `InvalidHierarchyForSlice(var)` as a request does, `Ok` for a set built from a `SliceWith`, and, on the checked set, `Invalid(OtherCompiledSchema)` for a store of another compiled schema. A host calls it once on the first store it builds; a later change of the hierarchy is seen by the next call or request. `PolicySet::check_store` (internals) is a different method: it converts an `UncheckedStore`. |
| `Store::ancestors(&EntityUid)`, `UncheckedStore::ancestors`, `SliceWithHierarchy::{principal,action,resource}_from_store(&Store, uid)` | `ancestors` reads the index entries of the entity (the transitive closure the store holds); an entity absent from the store has none. On a key of the index that is not a UID key, it returns `LayoutError::Internal`, not a smaller set. `*_from_store` is `principal(uid, store.ancestors(&uid)?)` and the same for the others, and returns the same error. |
| `policy_original(i)` on the sliced sets | `(original_index(i), policy(i))`. |
| Docs on `AuthzError::InvalidForSlice` and `InvalidHierarchyForSlice`, `PolicySet::policy`, the loaders | The slice errors are caller or configuration errors (the request went to the wrong set, or the store and the set disagree on the hierarchy), not a property of the request. `PolicySet::policy` takes a position in the header of the compiled policy set and `SlicedPolicySet::policy` one in the sliced set. The loaders keep nothing of the bytes of the compiled policy set: `finish` copies the hash, the schema id, the payload and the sections. |

The compiled policy set carries no `@id` annotations: the ids come from the policy text that cedarc reads, and they enter the
input hash of the compiled policy set. A caller that wants its own ids names the policies before it calls cedarc
(`--policies-format pb`, with the ids set in the protobuf). `@id("m3")` still gives the id `policy3`
(`slicing_removes_policies_and_instructions` asserts it).

Loading peak (`cedarx-integration/tests/slice_peak.rs`, a counting global allocator, 300 policies pinned to
300 documents, 46,988-byte compiled policy set of kind full, sliced to one document with `optimize`; one run, the byte counts are
deterministic):

| load | peak above the start | live after (the set) |
|---|---|---|
| sliced, `from_bytes` | 378,411 B | 6,031 B |
| sliced, `from_vec` | 360,267 B | −40,957 B (the set, minus the input `Vec` that the call frees) |
| plain `UncheckedPolicySet`, `from_bytes` | 378,310 B | 332,032 B |
| plain, `from_vec` | 336,232 B | 285,044 B |
| sliced decision, `from_bytes` | 420,411 B | 18,558 B |

The sliced set that remains is 6,031 B against 332,032 B for the plain set. The peak is 63 times what remains: the
loader decodes the whole compiled policy set before it slices. `from_vec` lowers the plain peak by 42,078 B (the compiled policy set is
46,988 B) and the sliced peak by 18,144 B only, because on this set the sliced peak is in `slice_program`, after the
copy of `from_bytes` was dropped. A set whose decode dominates would gain the size of the compiled policy set. The decision row
is the compiled policy set of the same policies compiled as a decision program (a different size).

### 14.2 The decision program

What `UncheckedSlicedDecisionSet`, `SlicedDecisionSet` and `SlicedDecisionSession` do (the full-kind types take no
kind parameter, so no existing call needs one):

- The load is shared with the full kind (`load_core::<K>`). For the decision kind it skips the full-kind check
  (`check_kind` for `K = Decision` passes a compiled policy set of kind decision and refuses a full one with `SlicingError::Load`), calls
  `slice_program` with a one-byte effects vector (`[0]`: the decision is one result slot), and leaves `table.ids` and
  `table.effects` alone. `policies()` lists every policy of the compiled policy set, `len()` is the count of the compiled policy set and
  `SliceReport::dropped` is 0. Dropping the id strings is a separate memory choice and is not made here. The fuel is the
  instruction count of the compiled policy set, as for the full kind (§4.9, option (a)).
- A compiled policy set of kind decision with templates is loaded unfiltered (§4.5) and runs as `UncheckedPolicySet::decide`; its fuel is
  the length of its program.
- `decide(vm, store, req)` checks the request first (`slice_matches`, then `slice_hier_matches`), then runs
  `exec_prog_f` on the sliced program at the fuel of the compiled policy set with one result slot, and returns `Allow` iff `res[0] == 1`.
  A refused request returns before it touches `vm`.
- If `slice_program` keeps no permit (`keep` empty), the sliced program has no instruction that writes a slot: the forbid
  blocks and the default deny end in `Halt` with no `SetRes`. `decision_never_allows` asserts it: the sliced program of
  the 24 pinned policies for a principal that no policy names has no `SetRes` or `SetResLit`. The set then returns `Deny`
  without running the VM, since `slice_run` runs the sliced code with `PState.init 0` while the main crate has one slot.

Theorem `CedarxProofs.SliceDecision.end_to_end_sliced_decision` (`cedarx/verif/CedarxProofs/SliceDecision.lean`, composed from
`slice_run`, `progRun_sliced` and the decision path of `end_to_end_decision`). It takes the
hypotheses of `end_to_end_sliced`, with `compilePolicySetEncoded ps schema .decision md` and an effects vector `effs` of
length 1 in place of `kps.effects`.
Its conclusion: the kind byte is `KIND_DECISION`, the decoded set has no template, and either `sp.keep` is empty and Cedar's
decision is `deny`, or `sp.keep` has one entry and `FullProgOK_f` holds for the sliced program at the original fuel and
one slot, with the slot equal to 1 exactly when Cedar's decision is `allow`. It ends at `exec_prog_f` plus the read of
slot 0 (`Authz.slot_decision`), not at a kernel `decide`: a `decide_f` in the kernel would need a Verus run and a new
Aeneas extraction, and the main-crate code it would replace is one comparison. There is no `_checked` variant: `slice_matches_sound` and
`slice_hier_matches_sound` already say what the per-request check guarantees. `Axioms.lean` guards the theorem; it
depends on `propext`, `Classical.choice` and `Quot.sound` only.

Trusted, as in §7.4 (not translated): the one-byte effects, the `keep` empty shortcut, the read of `res[0] == 1`.

Tests (`cedarx-integration/tests/slice.rs`): the sliced decision against the unsliced decision program, the full program and
cedar-policy, on the grids of the full-kind tests (`few`, `many`, `pinned`, `hier` sets, the seven subsets of the fixed
variables, optims on and off, checked and unchecked, `from_bytes` and `from_vec`, with and without hierarchy); a request
for other identifiers than the fixed ones is `InvalidForSlice`, a store whose closure differs from the claim is
`InvalidHierarchyForSlice` (`decision_hierarchy_checks`); the repository's fixtures; sets with templates; the
`keep` empty case.

## 15. Jump elision and constant branches

`slice_program` has two steps beyond the rewrite of §4.1: constant branches and jump elision. Tests:
`kernel/src/slice.rs` (the unit tests), `cedarx-integration/tests/slice.rs`.

### 15.1 Why the rewrite leaves jumps

The rewrite of §4.1 writes `Jmp(t)` over the first instruction of a dropped scope test (`ldvar_; pshref; eqcell; jmpfal t`),
and the three instructions after it are not marked, so `t`, the start of the next policy, is the next kept instruction:
the `Jmp` jumps to `pc + 1` in the sliced program. Each dropped policy would leave one, and a request that enters an action
block would run the ones of its block in a row. In the decision program the dropped scope test is often followed by
`PushBool(false); JmpFalse(next)`; `mark_op` marks both successors of a `JmpFalse`, so the whole tail of the policy
would be kept. `fuse` turns the pair into a `Jmp` after the slice, too late to drop the tail. No load-time pass
removes either: `fuse` and `fuse_var_eq` keep every position.

### 15.2 The steps

Both parts are in `kernel/src/slice.rs`.

- **Constant branch (pass 1).** A marked `PushBool(c)` followed by `JmpFalse(t)` or `JmpTrue(t)` is rewritten, like the windows
  of §4.1, to `Jmp(u)`: `u` is `t` when the branch is taken for `c` and `pc + 2` when it is not (`fold_to`, `fold_at`). The pair
  leaves the stack as it found it, so `u` is where it goes on. `ops[pc+1]` is marked only if another instruction reaches it.
  `pc + 2` is computed only when it fits a `u32` (`skip_pair`); otherwise nothing is rewritten. On the full program this
  changes nothing: the full stub is `PushBool(false); SetRes`, which has no branch. In the decision program it drops the tail of
  the stubs.
- **Elision (a step of pass 2).** `elide_jumps` scans the instructions backward. A marked `Jmp(t)` at `pc` with `pc < t < n` is not
  kept when `t` is at most the next kept instruction after `pc` (so there is none in `pc+1..t`). `newpc` counts the kept
  instructions, `emit` copies them. `reach` still has every marked instruction and `closed_at` checks the successors against it.
  `kept` is a subset of `reach`.

Soundness conditions, as pass 3 checks them (`emit`, `elided_ok`) and the proofs use them:

1. every kept instruction is marked; every marked instruction that is not kept is a `Jmp(t)` with `pc < t`, `t` marked and
   `t < n`;
2. `newpc[t] == newpc[pc]` (no kept instruction in `pc..t`, since `pc` itself is not kept) and `newpc[pc] < m`, the number of kept
   instructions: some kept instruction is at or after `t`, so the image exists. A jump to `pc`, or a fall-through into `pc`, lands on
   the kept instruction that the `Jmp` would have led to, because `newpc` of both is the same;
3. heights: `wf_at` of a `Jmp` gives `hs[t] == hs[pc]`, so the image of `pc` has the height that a predecessor's `wf_at` asks for. For
   a chain of elided `Jmp`s this is by induction on `n - pc` (`lemma_elided_hs`); a `Jmp` is the only instruction elided, so
   no stack effect is lost;
4. a `trybeg` handler, a `jmpact` entry or default and a `jmpfal`/`jmptru` target are mapped through `newpc` like any target. One
   of them that is an elided `Jmp` gets the image of the kept instruction its chain of `Jmp`s leads to, which is where the VM goes from
   it, with the same stack. `trybeg` needs only `hs == 0` at its own position. The table is sorted by the UID's fingerprint, not
   by target, so the renumbering keeps it sorted;
5. a `setres`/`seterr` is never elided, so the used slots and `rank` are as before; pc 0 may be elided (its image is 0).

If `elide_jumps` is wrong (it is not trusted: its postcondition is only `r.len() == reach.len()`), `emit` returns
`SliceError::Internal(pc)`. When no `Jmp` is elided and no pair is folded the output is that of the rewrite alone
(`default_pin_keeps_in_windows` checks it on one program).

### 15.3 Proofs

- Verus: `lemma_rewrite_wf_at` has the case of the pair (`wf_at` of `PushBool` and of the jump give `hs[t] == hs[pc]` and
  `hs[pc + 2] == hs[pc]`); `compact_ok` and `lemma_elided_hs` cover the elision; `lemma_compact_wf_at` and `lemma_slice_wf` take `kept`.
- Aeneas: `elide_jumps`, `elided_ok`, `fold_at` and `skip_pair` are in `Funs.lean`.
- Lean (`CedarxProofs`): `SliceAbs` has `foldTo`, a fifth case of `AbsRewrite` and of `rewrite_sim`, and `CompactHyp` has the
  set `Z` of marked instructions that are not copied (`zjmp`); `compact_step` takes `¬ Z s.pc` and `compact_sim` is
  not lock-step: at an instruction of `Z`, `E1` takes its `jmp` and `E'` stays, and `pexec_mono'` gives the missing
  fuel (`ORel.ne_fuel`). `SliceRust` has `skip_pair_ps`, `fold_at_ps`, `FoldOK`, `ElideOK`, `elided_ok_ps`, and `emit_loop_ps`
  over `kept`; `SliceFacts` has `kept`, `esub`, `emit` and `elide`. `elide_jumps` has no spec in Lean: the proof reads only that it returned
  a vector, whose `emit` checks give everything. `SliceLink` has `facts_elide`, `facts_hgt` (the Lean form of
  `lemma_elided_hs`), `compact_hyp` with `Z`, and `compact_wf` over `kept`. `slice_run` quantifies over `c'`, which is `cOf` over `kept`. The guards of `Axioms.lean` use
  `propext`, `Classical.choice` and `Quot.sound` only.

### 15.4 Effect

The elision and the constant branches remove every `Jmp(pc + 1)` that dropped scope tests leave, and the tail of the
decision-program stubs. A removed instruction saves 44 bytes (40 for the `Op`, 4 for the height), and a request
that enters an action block does not run the chain of `Jmp`s. On the `slice_bench` set (§11.1: all policies
`principal == ...`, the principal's block reached by `jmpuid`) the effect is small: for a principal, 16 of the 1,949
marked instructions are elided. The elision adds the vector `kept` of `n` bytes during the slice, which raises the
loading peak by that amount.

### 15.5 What the steps do not do

The stub rewrite (the `PushBool(false); SetRes` that stays for each full-program policy whose scope test failed in value form, §4.1
"Not covered") is not done. With the elision in, it would save the ops and the policy-table entries of the stubs only.
