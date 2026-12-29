# cedarc as a pipeline of passes

This document says how the Lean compiler in `spec/CedarcSpec/` is divided into passes, which
optimizations each pass holds, and how the proofs are organized. [`COMPILER_DESIGN.md`](COMPILER_DESIGN.md)
describes each definition and proof in detail. Lean names are those of `spec/CedarcSpec/`. A bare
"Definition n" is a definition of this document; the definitions of `COMPILER_DESIGN.md` are named with
their document.

## 1. Vocabulary

<a id="def-path"></a>
**Definition 1 (Compilation path).** A *compilation path* is the sequence of passes a policy set
goes through for one kind of program ([`BYTECODE_DESIGN.md` Definition 2](BYTECODE_DESIGN.md#def-kind)):
the *full path* (`cedarc --full`, `Exec/FullPath.lean`, namespace `Cedarc.FullPath`, kind `.full`)
and the *decision path* (`cedarc --decision`, `Exec/DecisionPath.lean`, namespace
`Cedarc.DecisionPath`, kind `.decision`). A path names the procedure, and a *program* the object it
produces. The two paths share passes, in the namespace `Cedarc.Pass` (`Exec/Tree.lean`,
`Exec/Schedule.lean`, `Exec/Structure.lean`, `Exec/Cost.lean`, `Exec/ActionHolds.lean`,
`Semantics/TreeSem.lean`, theorems in `Thm/Pass/`).

<a id="def-pass"></a>
**Definition 2 (Pass).** A *pass* is a function from one representation of the program being
compiled to the next, with one theorem that its output means what its input means. The *pipeline*
is the list of all passes of §2.

| pass | what it is in compiler terms | definitions |
|---|---|---|
| `check`, `type` | front end: validation and typing, one pass, `typePolicies` (`Exec/Policy.lean`) | `typePolicies`, then `normMerged` |
| P1 `specialize` | partial evaluation of the policy set for a set of request environments | `restrictItem` (decision), `classTyping` and `falseEverywhere` (full), `Merged.restrict` |
| P2 `dispatch` | construction of a decision tree on the request (match compilation) | `Tree`, `indexTree`, `splitTree`, `dispatchTree`, `classTree` (full), `decisionTree`, `factoredTree` (decision) |
| P2m `merge` | classes of actions with equal items share a leaf | `classKey` with positions (decision), `actionClasses` (full), `mergeAction` |
| P3 `schedule` | ordering and early exit | `schedule`, `branchTree`, `cut`, `sortByCost` |
| P4 `structure` | items to structured code (`IR.Code`) | `block`, `fullBlock`, `classBlock`, `needsHandler`, `stop`, `peel` |
| P5 `simplify` | `Code` to `Code` | `mergeAction` (`Exec/Simplify.lean`) |
| P6 `lower`, P7 `select` | structured code to jumps; instruction selection for the expression leaves | `Assemble.lean`, `Compiler.lean` |
| P8 `peephole` | `[Instr]` to `[Instr]` | `progCode`: `dropNopJumps` (`Exec/Steps.lean`) |
| P9 `pack`, `encode` | hints resolved, arena, compiled policy set | `resolveHints`, `toPackedProg`, `Wire` |
| `load` (Rust) | the passes that run at load time | `prog::verify`, `prog::fuse_program` |

## 2. The pipeline

Each level has a semantics, each pass a theorem that its output means what its input means.
The two paths differ only in what is observed (§2.3).

```
    policy set, schema
 │  P0 check, type    typePolicies: schema well formed, checkEntities, mergedIn in every
 │                    environment; one merged typing per policy (Exec/Policy.lean)
 │                    normMerged: rewrites a policy where that shares a read, and its typing
 │                    with it, without typing it again (Exec/Normalize.lean)
L0  typed policy set                     Cedar's isAuthorized, per request of an environment
 │  P1 specialize     (policies, envs) → items, one list per leaf environment group
L1  items  {pos, effect, typing restricted to the leaf's environments}
 │  P2 dispatch       per-action item lists → Tree (action classes, type splits, UID index)
 │  P2m merge         leaves with equal items → one leaf
L2  dispatch tree     leaves: item lists, nodes: tests on action / type / UID
 │  P3 schedule       order items inside a leaf, early exit            (decision path)
 │  P4 structure      leaf → Code (blocks, handlers, stop)
L3  IR.Code                              Code.exec
 │  P5 simplify       Code → Code
 │  P6 lower          Code → [Instr] with expression leaves compiled by P7 (Assemble.lean)
L4  Instr + literals                     InstrSem
 │  P8 peephole       dropNopJumps: delete `jmp (pc+1)` (Steps.progCode, run on both paths)
 │  P9 pack, encode   hints resolved, arena, compiled policy set
L5  .cepa             [load: decode, verify, fuse, specialize to a store]
```

### 2.1 The typing pass

`typePolicies ps schema` (`Exec/Policy.lean`) checks a policy set once and returns one merged
typing per policy. It runs `Schema.validateWellFormed`, then `checkNames` (`checkEntities` on
every policy, which rejects a policy that names an undeclared entity type or action in a
branch that `typeOf` does not visit), then `mergedIn p schema.environments` on every policy.
`compilePolicySet`, `compileDecision` and `compileSetT` call it once. Cedar's validator appears
only in the statements of the theorems (`Thm/Compilation/Spec.lean`). `typePolicies_accepted` and
`typePolicies_ok_of_accepted` say the pass accepts a set exactly when the schema is well formed
and `validatePolicies` accepts it, through `validatePolicy_ok_iff_typechecks` and
`checkTyping_ok_iff`.

An annotation of the merged typing (`Merged.MTypedExpr`) holds the slim form of the node's result,
`Merged.Slim`: the type, `safeT`, `readsT` (the entity reads that no `has` inside the typed
expression guards) and `guardsT` (`Exec/Safe.lean`). For an `if` whose condition has type `tt` or `ff`, `readsT` skips the unreachable branch, so the reads of a node are at most its size ([`COMPILER_DESIGN.md`](COMPILER_DESIGN.md) §3). The passes read these fields and not the
typed expression (`Compiler.annIs`, `attrHint`, `Pass.annSafe`, `DecisionPath.annFF`).
`Merged.atypeAll x sts` builds the `MTypedExpr` and the per-environment root results in one walk over
all environments, substituting each environment's action once at the root. `mergedIn` is
`typeAllIn` followed by `checkRoot` on each root in the order of the environments, so it fails
where `typecheckPolicy` does, with the same message. `ATree`, `atype`, `merge` and
`policyTypings` are the specification; the compiler does not run them. The theorems that tie
the two are in `Thm/MergedTyping/` (`atypeAll_merge`, `atypeAll_root`, `mergedIn_eq`,
`rootTypes_eq`, `Slim.lean`, `Subst.lean`).

`normMerged p m` (`Exec/Normalize.lean`) rewrites the policy and its typing together and calls
no `mergedIn`. `andM` and `notM` build the typing of `a && b` and `!a` from those of `a` and `b`
with `typeOfAnd` and `typeOfUnaryApp` on each environment's annotations. `rassocAt i b` is
`rassocCount i b` turns of `(a && b) && c` into `a && (b && c)`, and its typing `rassocAtM`
is `rotR` that many times. `rassocPolicyM` and `splitPolicyM` apply it to the bodies and rebuild
the `&&` and `!` nodes above them. `Thm/Authorization/NormalizeTyped.lean` proves the result is
the merged typing of the rewritten policy (`mergedIn_typed`, `normMerged_typed`). The key lemma
is `typed_rot`: `c` is typed under `cap ∪ (c_a ∪ c_b)` in one form and `(cap ∪ c_a) ∪ c_b` in
the other, the same list (`union_assoc`), where `a && b` has no type error (`nx_assoc`); the result
types agree because `&&` on `ff`, `tt` and `anyBool` is associative (`andS_assoc`).
`Normed p q` says `q = rassocPolicy p ∨ ∃ k, q = splitPolicy k (rassocPolicy p)`, and
`normMerged_inv` and `normAll_inv` state it for the pass.

The template blocks (`templateBlock`, `templateDecisionBlock`) type the trueified template with
`mergedIn` over `envsLive`: a template that fails in some environment is valid and its block is
built over the others, which `typePolicies` does not do. They then put the trueified template
through `normMerged`, as `fullProg` and `decisionProg` do the static policies.

### 2.2 L1, P1 `specialize`, and the typed IR

The typing is not computed again between passes. What makes that possible is in
`Exec/MergedTyping.lean`:

- `merge x ts` is pointwise in the list `ts` of per-environment typing trees: every node of the
  result is built from `ts.map ann` and `ts.map (·.kid i)`. And `atype env x ∅` for one
  environment does not depend on the others. So the typing of `x` over a sublist of the
  environments is the typing over all of them with the other environments' entries filtered out of
  every annotation list: `restrict keep (merge x ts) = merge x (ts.filter keep)`. The expensive
  part (`typeOf` in each environment) is not run again for a class, a type group or a fused
  conjunction.
- `compileAt` drops what the typing decides: a conjunct typed `true` by a safe typing is not
  compiled (`isTrue`, [`COMPILER_DESIGN.md` Definition 8](COMPILER_DESIGN.md#def-decided)). So specializing a policy does not
  rewrite its expression. It restricts the typing to the leaf's environments, and `compileAt`
  folds the rest.

The item of a policy is (`Item` in `Exec/Tree.lean`):

```
structure Item where
  pos    : Nat                 -- result slot, and the identity of the policy
  allow  : Bool
  m      : Merged.MTypedExpr        -- typing of p.toExpr, restricted to the leaf's environments
```

P1 is: `restrict` to the environments of the leaf, and drop the item if its root is decided
`false` by a safe typing (`falseEverywhere`). Analyses read the annotations without typing
anything:

- the *conjunct view* of `m`: the `and` spine of `p.toExpr` (the scopes, then `flat` of the
  condition), as sub-typings. The annotation of each conjunct was computed with the capabilities
  the earlier conjuncts give it, so `safeT` on it is the capability-aware judgment;
- `decided b m`, `deadEverywhere m`, and `safe m` (every node's annotation is `safeT` in every
  environment);
- the block of an item is `stop` when the root is decided `true` and safe.

In the full path, a class of actions decides the action scope, so `classTyping` restricts the
typing to the class's environments, the node of the action scope is typed `true` in all of them,
and `compileAt` folds it. The error handler of such a policy is decided on `dropAction p`
(`scopeOnly` is true for `permit(..., action, ...)` with no condition and false for a policy with an
`action in [...]` scope), so a class that decides the scope does not add a handler.

What the typed IR asks of the proofs: `restrict_merge`, by induction on `x`, and the statements
of the theorems for `merge x ts` with any list `ts` of trees. The invariant of an annotation is
"what `typeOf` returned at that node in that environment, under the capabilities of the original
expression" (`atype_agrees`), stated through `slimAnn`. It is not restated for a rewritten
expression, because P1 does not rewrite one; `normMerged` does, and `mergedIn_typed` proves the
invariant for its output.

A rewrite that changes the *context* of a node changes its capabilities, and so what its
annotation should be. Reordering conjuncts is one: `c has a && c.a == 1` types `c.a` with the
capability `c has a`, and `c.a == 1 && c has a` does not typecheck. `peel` moves only the
conjuncts of a prefix, in order, so a moved conjunct has none before it, and the rest keeps the
typing it had, under the capabilities of the prefix, and is compiled where the prefix holds
(`Code.guard`). Re-associating `&&` does not change the capabilities a conjunct is typed under,
as lists (`union_assoc`).

### 2.3 One pipeline, two observations

The full program observes the status of every policy (`stat`: satisfied, not, or the error); the
decision program observes `allow`/`deny`. Define the equivalence of item lists under an
observation:

- `≈status`: same status for every policy on every request of the leaf's environments;
- `≈decision`: same decision on every request of the leaf's environments. An item that errs counts
  as unsatisfied. This is why the decision path may drop an unsafe conjunct's handler where the
  full path may not.

P1, P3 and P5 take the observation as a parameter, and the rules that hold only under `≈decision`
are marked in §4. P2 (dispatch) is the same for both: the tree and its tests do not depend on what
the leaves observe. That is why `FullPath.lean` and `DecisionPath.lean` share `Cedarc.Pass`.

### 2.4 L2 and P2 `dispatch`

A tree whose nodes are the tests the VM has and whose leaves are lists of `Item`:

```
inductive Tree where
  | leaf   (envs : List TypeEnv) (items : List Item)
  | action (classes : List (List EntityUID × Tree))        -- jmpact on the action
  | typeIs (v : Var) (cases : List (EntityType × Tree))
  | uid    (v : Var) (groups : List (EntityUID × Tree)) (rest : Tree)   -- jmpuid on a UID
  | seq    (a b : Tree)
```

`seq a b` runs `a` then `b`: the full path runs the dispatch and then the index of the policies
scoped to every action. `lowerTree` takes two block functions, `blk` for the leaves and `blkIn us`
for the leaves under the class `us`, because the block of an item in a class is `classBlock envs
us`. `dispatchIn`, `typeChain` and `uidChain` are the node constructors of the lowering. The
construction:

1. per action: P1 on the environments of the action, giving one item list per action;
2. an `action` node over classes of actions (§2.5), the largest class last (`largestLast`);
3. under each class, `typeIs` nodes where the cost model says they pay (`splitVars`);
4. under that, `uid` nodes for the pinned items where it pays (`paysPinned`).

The cost models are two functions, one per path: `paysFull` (`Exec/Cost.lean`) and `pays`
(`Exec/DecisionPath.lean`). Both compare the instructions of the tests with the instructions a
split saves, and they differ in what counts as saved
([`COMPILER_DESIGN.md` Definitions 26 and 33](COMPILER_DESIGN.md#def-pays-decision)).

### 2.5 P2m `merge`

The class of an action is decided by comparing its items, positions included. Two actions whose
item lists are equal up to the profile of the typings ([`COMPILER_DESIGN.md` Definition 30](COMPILER_DESIGN.md#def-signature)) share a leaf. The merged leaf
is the first action's items with the typing restricted to the union of the environments: `restrict`
again, and no `typeOf`.

The proof obligation of the merge is one lemma: if two item lists are equal up to the profile, the
code compiled from the typing over the union is the code of either action. This is the invariant of
[`COMPILER_DESIGN.md` Definition 31](COMPILER_DESIGN.md#def-class-decision), stated as a lemma about one function (`profile_restrict_union`,
`safeItem_restrict_union` in `Thm/Pass/Merge.lean`). The key (`classKey`) is the profile and the
position of each item. It keeps the actions covered by different scope-only policies in different
classes, so each such class has the block `stop true` and no `mkset`, and the `jmpact` has an entry
per action.

A stronger merge holds under `≈decision` only: two classes with different positions but equal
output code (here `stop true`) share one block, since for a decision class the policy that produced
the `stop` does not matter. It is a rewrite of the code (§2.7, `mergeAction`), and not a merge of the
leaves of the tree, because the meaning of a merged class as a tree is not the decision over the
environments of both actions (the policy of the first class does not hold on the second's action).
Only its code is the same. It merges the classes whose `IR.Code` is equal without expression
leaves, and drops the classes whose code is that of the last class. It does not merge classes whose
expressions compile to equal instructions from different policies. Under `≈status` the positions
matter and the merge is not allowed; the full path does not use it.

### 2.6 Early exit, P3 `schedule` and P4 `structure`

*The decision rule.* Cedar denies if some forbid is satisfied, otherwise allows if some permit is
satisfied, otherwise denies. A program that only needs the decision can stop as soon as it knows the
answer: at the first satisfied forbid (deny), or, once every forbid has been tested and none is
satisfied, at the first satisfied permit (allow). That is the `stop` of `block` and the `cut` after
an item that is always true. The `stop` ends the whole program (`halt`), not just the block.

*Why it is a problem for the tree.* Because a `stop` ends the program, the meaning of a leaf depends
on what comes after it. Take a permit that applies to every action. Running it once, outside the
dispatch, looks like a saving, since it is otherwise copied into every class. But if it runs
*before* the dispatch and is satisfied, the program stops with *allow* and never tests a forbid in
the class of the request's action, which might have denied. If it runs *after* the dispatch, it is
never reached, because every class ends with a `halt` that denies. So the rewrite is only correct
if the forbids run before the dispatch and the permits after it, and the classes stop ending with
`halt`. Every rewrite of the tree that moves items across a node has to reason about which `stop`s
skip which code.

*The choice.* The meaning of the tree has no early exit, and the `stop`s are added afterwards.
`holds req q t` (`Semantics/TreeSem.lean`) is the meaning of a tree without early exit: some item of
the leaves that the request reaches has the property `q`. A leaf means that some item of the leaf has
`q`; an `action`, `typeIs` or `uid` node selects a child by the request's action class, the type of
a variable, or the UID of a variable, as the code does; `seq a b` and the `rest` of a `uid` node
combine by OR; `halt` means nothing. In the decision path `q` is "satisfied, and a forbid" or
"satisfied, and a permit", so the meaning of a tree is a pair of booleans, *some forbid is
satisfied* and *some permit is satisfied*, and the decision is "not the first, and the second".
That is an OR over items, and moving items across a node is regrouping an OR, which commutes and
associates with no reasoning about halts.

`Thm/Pass/DecisionTree.lean` proves the decision for the tree and not for its code. `Decides O ps
envs t` says that, on a request of an environment of `envs`, the pair is Cedar's, and
`decisionTree_decides` (`Thm/Pass/Decision.lean`) says it for the tree `DecisionPath.decisionTree`
builds. The leaf (`branchTree`) means that some forbid of its items is satisfied
(`holds_branch_forbid`) and that some permit is (`holds_branch_permit`); the `cut` and the index on
UIDs are in the tree and do not change what it means (`cut_sat`, `holds_indexTree`, which needs that
an item pinned to a UID is satisfied only on that UID). The nodes pass the meaning of the child the
request selects (`holdsClasses_spec`, `holdsCases_spec`, `Thm/Pass/Order.lean`; `typeIs_decides`,
`action_decides`).

The early exit is in the lowering. `lowerTree_phase` (`Thm/Pass/Order.lean`) says that the code of a
tree of one effect's items (leaves, `uid` and `seq` nodes), whose blocks end the run if the item is
satisfied and otherwise leave the stack and the slots, ends the run exactly when the tree holds: an
OR may short-circuit. `branchTree_exec` says that the code of the leaf, the forbids, then the
permits, then `halt`, halts with `1` exactly when no forbid and some permit holds. Those two lemmas
are the only places where `stop`, `cut` and the order of the phases are reasoned about. `allow_iff`
is Cedar's rule (no forbid, some permit); it turns the pair into the decision and has no early exit
in it.

*Where `cut` is.* `cut`, `runForbids` and `runPermits` are applied where the leaf is built
(`branchTree`, with the definitions in `Exec/Schedule.lean`). `indexTree` indexes the lists that
`cut` leaves, and `paysPinned` decides whether to index from the groups of those lists, so the cut
changes the tree and not only the code.

The full path has no early exit: every policy's status is needed, so every block runs.

### 2.7 P5 `simplify` on `IR.Code`

`Code` has a semantics (`Code.exec`), which makes it the place for rewrites that do not need the
typing. Each rewrite is a lemma `exec c = exec c'` or a refinement, for all frames. The assembler's
correctness is stated for all `Code`, so no rewrite touches it. The expression leaves of `Code`
carry their typing (`expr m`), so a rewrite that moves a leaf has the condition of §2.2 on
capabilities.

`mergeAction` (`Exec/Simplify.lean`) is applied by `DecisionPath.codeOf` to the code of the tree.
Its theorems are `mergeAction_exec`, `mergeAction_leavesOK`, `mergeAction_leavesCompile` and
`mergeAction_bound` (`Thm/Pass/Simplify.lean`): the rewrite runs as the code it rewrites on every
request, so `BranchOK` and `bound` pass through it.

### 2.8 L4 and after

P6 `lower` and P7 `select` are `Assemble.lean` and `Compiler.lean`. P8 `peephole` works on
`[Instr]`: its one step, `dropNopJumps`, is proved against the program machine through `Refines`
([`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §3.1) at level 4 (§5.1). The load-time
rewrites in the Rust loader (`verify`, `fuse_program`) are the same kind of pass, proved in Lean
against the Aeneas translation, and run at load: [`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §6.8 gives the reason
the superinstructions are not in the format.

## 3. Optimizations, by pass

| optimization | pass | path |
|---|---|---|
| `falseEverywhere`: drop policies typed `false` by a safe typing | P1 | both |
| drop conjuncts typed `true` and safe (`compileAt` folds a conjunct the restricted typing decides) | P1, P7 | both |
| retype without the action scope the dispatch decides (`classTyping`) | P1 | full |
| classes of actions: `actionClasses` (full), `classKey` (decision) | P2 | both, two keys |
| split on the principal's and the resource's type: `paysFull` and `pays` | P2 | both, two cost models |
| UID index (`jmpuid`): `indexTree` | P2 | both |
| a conjunct that repeats an earlier conjunct or an earlier condition is deleted (`dedupConj`) | before P1 (a rewrite of the policy) | both |
| an item that an earlier item of the same effect, scopes and a subset of its conditions dominates is dropped (`dropDominated`) | P1 (on the items) | decision |
| an empty leaf next to another tree in a `seq` is deleted (`dropEmptyLeaves`, through `phaseTree`) | P2 | decision |
| `jmp (pc+1)` is deleted and the targets remapped (`dropNopJumps`) | P8 | both |
| conjuncts of a condition nested to the right where a later conjunct repeats a node of the leftmost path of an earlier one (`normMerged`) | before P1 (a rewrite of the policy) | both |
| classes of actions with equal code share one block, and a class with the code of the last is dropped (`mergeAction`) | P5 | decision |
| forbids that every class shares run once, before the dispatch (`factoredTree`); a permit is shared only if it comes after the other permits of every leaf (`hoistableLast`) | P2 | decision |
| `cut` after an always-true item | P3 | decision, applied in `branchTree` |
| order the items of a branch by the instructions of their blocks, cheapest first (`sortByCost`) | P3 | decision |
| no handler for a policy whose typing is safe in every environment of its leaf (`safeItem` in the decision path, `safeAnns` in `block` in the full path) | P4 | both |
| entity reads under a `has` guard of the same expression count as safe (`safeTC` carries the guards through `&&` and `if`) | P1 (safety analysis) | both |
| the leading conjuncts of a policy that cannot raise an error are tested before its error handler (`peel`, `Code.guard`), and a condition `a && b && c` with a safe `a` is nested after it (`splitPolicy`) | P4, and a second rewrite of the policy | both |
| decided booleans, dead nodes, attribute hints (`foldB`, `annIs`) | P7 | both |
| jumping code (`condAt`) | P7 | both |
| hint resolution (`resolveHints`) | P9 | both |
| superinstructions, `resize`, hinted lookups | load (Rust) | both |

`sortByCost` orders by the instruction count of the block, not by the probability that a request
satisfies the item. A phase is satisfied independently of the order of its items, so
`splitBranch_ok` and `splitFall_fsound` hold with the same statements. The full path is not ordered,
because every block runs there.

On a request that does not conform to the schema the full program may fault where it reported
`attrDoesNotExist` for a missing required context attribute ([`DESIGN.md`](DESIGN.md) §4.2). The checks of the
compiled schema reject such a request before the run, and the theorems do not cover it.

Not every optimization of the design applies to both paths. A permit run after the permits of its
class loses the early exit of the requests it allows, which is why only `hoistableLast` permits are
shared. Batch ideas that are about how the runtime calls the kernel (sharing lookups across a batch,
grouping requests by action, a columnar loop, a JIT) are not compiler passes; `BYTECODE_DESIGN.md`
§9 gives the reasons for the ones that were rejected.

## 4. Proof structure

- **One theorem per pass, in the semantics of its source and target.** P1 against Cedar's
  `isAuthorized` restricted to requests of the leaf's environments, under `≈status` or `≈decision`.
  P2 against the semantics of `Tree`, which is the leaf's semantics at the node whose test the
  request satisfies (`dispatchIn_exec`, `uidChain`, `typeChain`). P3 as a permutation lemma (full
  path) or the order-free meaning of §2.6 (decision path). P4 against `Code.exec`. P5 as `exec`
  equality or refinement. P6 and P7 against `InstrSem`.
- **The top-level theorems compose the passes.** The compiler half of `end_to_end` is one chain
  through `Thm/Pass/Full.lean` or `Thm/Pass/Decision.lean` and `Thm/Program/Assemble.lean`.
- **Size theorems.** `Thm/Pass/Size.lean` proves the size of the output with constants for each
  combinator, one bound per combinator and one per path (`FullPath.codeOf_bound`,
  `DecisionPath.codeOf_bound`), with the constants of the table in
  [`COMPILER_DESIGN.md`](COMPILER_DESIGN.md) §12.
- **Equality of the two compilers.** `cedarc` is deterministic. The Lean and the Rust `cedarc` write the same
  bytes for the benchmark cases (`--full` and `--decision`), which the differential test `static_diff`
  (`cedarx-integration/tests/static_diff.rs`) checks; `rust_cedarc_policy_set_encoded` proves it for the Rust
  functions that the kernel translates, when they return ([`CEDARC_RUST.md`](CEDARC_RUST.md) §1).

## 5. OptPasses steps

<a id="def-step"></a>
**Definition 3 (Optimization step).** An *optimization step* (`Step`) is a rewrite at one of five levels of the
compiler, with one function and one proof that its output means what its input means: it keeps the
invariant `Inv` of the level and is `Sim` to its input (`PolicySim` at level 0, `ItemsSim` at level 1, §5.1). The Lean and the Rust `cedarc` each run a fixed sequence of steps: the order is
written as plain function calls, with no list of step names, no enum and no trait object. In Lean the
order is stated twice, as a function (`Exec/Steps.lean`) and as a list of `Step`s (`OptPasses.lean`),
and a theorem says they are equal. In Rust the order is a function (`kernel/src/steps.rs`), and a
refinement theorem states it against the Lean list.

### 5.1 Levels

`spec/CedarcSpec/OptPasses.lean` defines `Level ctx α` with an invariant `Inv`, a relation `Sim`
(reflexive and transitive) and, for a `Step L`, a function `run` with two proofs: `inv` (the output
keeps `Inv`) and `sim` (the output is `Sim` to the input, when the input satisfies `Inv`).
`Step.pipeline L steps` composes a list of steps; its proofs are by induction on the list.

| Level | Value | `Sim` (what the output keeps) | `Inv` | Steps in the tree | Transfer lemma |
|---|---|---|---|---|---|
| 0 | policy and its `MTypedExpr` | same effect, same id, no more expression nodes, same `status` or `decision` on the requests of the environments (`PolicySim`) | the typing is `mergedIn` of the policy | `dedupConj`, `normStep` (in both sequences); `retype` (any rewrite, costs one `mergedIn`) | `target_transfer`, `item_facts_of_inv` (`OptPassesTransfer.lean`, `OptPassesFacts.lean`) |
| 1 | list of items | `status`: permutation of (position, effect, status); `decision`: same satisfied permits and forbids (`ItemsSim`) | each item's typing is `mergedIn` of its policy | `dropDominated` (`decision` only), `mapItems`, `reverseItems` | `faithful_transfer`, `item_target` |
| 2 | `Tree α` | `holds req q` unchanged for every `q` | none for `Level2`; `Level2P P` (`OptPassesTree.lean`) has `Phased P t`, the shape that `lowerTree_phase` reads | `dropHalt` (`Level2`, not run); `dropEmptyLeaves` (`Level2P`, run on each phase of a leaf of the decision program) | `decides_transfer` |
| 3 | `Code` | same `exec`, `LeavesCompile`, `LeavesOK` (`CodeSim`) | none | `dropSkips`, `mergeActionStep` | `branchOK_transfer` |
| 4 | `CompiledProg` | `prun` verdict kept wherever the old one is not a fault | `IR.FwdProg`: every step of the run increases the program counter (`Thm/Program/Forward.lean`) | `noPeephole` (identity); `dropNopJumpsStep` (`OptPassesBytecode.lean`, run on both paths) | `IR.prun_fwd`, `assembleProg_correct` |

- `dedupConj` deletes a conjunct of a `when` body that equals an earlier conjunct or an earlier
  condition (`Rewrite.dedupPolicy`). `dedupPolicy_eval` shows the evaluation is equal on every request,
  errors included, and uses no typing. `Rewrite.retypeWith` types the new policy with `mergedIn` and
  returns its input when nothing was deleted or the new policy does not type. `nodes_dedupPolicy` shows
  the policy does not grow, which the size theorems need.
- `normStep` is `Normalize.normMerged`: it splits the first condition and right-nests the spines, and
  it computes the new typing from the old one (`normMerged_inv`).
- `dropDominated` is `Rewrite.dropDom []`: it drops an item when an earlier item has the same effect
  and scopes and a subset of its conditions. It is valid for `decision` only, and its type
  `Step (Level1 .decision)` says so, so the full program cannot call it.
- `dropEmptyLeaves` deletes an empty leaf that sits next to another tree in a `seq`. Its `run` is
  `dropEmpty` (`Exec/Tree.lean`), which equals `mapTree dropEmptyLeaf` (`mapTree_dropEmptyLeaf`).
  `phaseTree` is `dropEmpty (indexTree ..)`, and `branchTree`, `branchFall` and `factoredTree` build
  their phases with it, so the decision program runs the pass. `phaseTree_inv` shows through the step
  that a phase is `Phased`, which `lowerTree_phase` reads (`branchTree_shape`). A tree of `indexTree`
  has no `seq`, so on a phase the pass is the identity (`dropEmpty_indexTree`, `phaseTree_eq`), and
  the existing theorems about `branchTree` rewrite with `phaseTree_eq`. In Rust: `tree::drop_empty` (and the
  `drop_empty_classes`, `_cases`, `_groups` loops), `tree::phase_tree`, with `drop_empty_rel` and
  `phase_tree_rel` (`CedarcProofs/Tree.lean`).
- `dropNopJumpsStep` deletes every `jmp (pc+1)` and remaps jump targets, the `jmpAct` table and the
  `tryBeg` target. Its function `Steps.dropNopJumps` is `Steps.deleteAt (nopAt instrs)`: one pass
  counts the kept positions (`prefixCounts`), one pass copies the kept instructions with their targets
  remapped (`newPos`). The proof is generic over the deleted positions: `Reloc del c c'` says `c'` is
  `c` with the positions `del` deleted, each a no-op of the machine (`NoOp`: it steps to the next
  position and changes nothing else), and every target remapped by the number of kept positions below
  it (`posMap del`). `reloc_refines` (the level's `Sim`) and `reloc_fwd` (`FwdProg` kept) hold for every
  `Reloc`, and `deleteAt_reloc` gives a `Reloc` for every `del` whose positions are no-ops. A new
  deleting step proves only that its positions are no-ops (`nopAt_noOp` for this one).
- The invariant of level 4 is `IR.FwdProg`: an invariant of the run's states holds at the initial
  state, is kept by every step, and every step from it increases the program counter. With it a run
  that ends with a verdict other than a fault ends within as many steps as the program has
  instructions (`IR.prun_fwd`), which is the fuel at which `prog_sim` runs the VM against the machine.
  `IR.assemble_forward` proves it of the assembler's output, from a static property of the code
  (`SegOK`: every jump goes forward, and every `tryBeg t` has its `tryEnd` at `t - 2` with every jump
  between them to at most `t - 2`), proved for the code of an expression (`compileAtL_seg`) and for each
  node of the structured code (`asmX_seg`). `compileProg` calls `assembleProg`, which is `IR.assemble`
  then `Steps.progCode` (`[dropNopJumpsStep]`), before `resolveHints`; `assembleProg_correct` is
  `assemble_correct` for its output, and `runProg_of_code` and the consumers in `cedarx/verif` and
  `cedarz/verif` use it.
- The transfer lemmas move the hypotheses of the existing leaf, tree and code theorems to the output
  of a step. For level 1 on the decision path, `codeOfItems_ok` applies `decisionTree_ok` to the
  output items through `over_of_inv` and `branchOK_congr`; `decisionCode_ok` is the theorem for the whole
  sequence.

### 5.2 The fixed sequences

Level 0 runs on each policy with its typing (`Steps.policiesAll`), then level 1 on the items of the
decision program. The full program has no level 1 step.

| Sequence | Lean function (`Exec/Steps.lean`) | Lean list (`OptPasses.lean`) | Rust function (`kernel/src/steps.rs`) | Steps in order |
|---|---|---|---|---|
| full program, level 0 | `fullPolicy` | `fullPolicySteps` | `full_policy` | `dedupConj .status`, `normStep .status` |
| decision program, level 0 | `decisionPolicy` | `decisionPolicySteps` | `decision_policy` | `dedupConj .decision`, `normStep .decision` |
| decision program, level 1 | `decisionItems` | `decisionItemSteps` | `decision_items` | `dropDominated` |
| full program | `fullCode` | `fullPolicySteps`, `FullPath.codeOf`, then `fullCodeSteps` | `full_code` | level 0 on each policy, `full_path::code_of_sa`, level 3 |
| decision program, level 2 (each phase of a leaf) | `phaseTree` (`Exec/Tree.lean`, called by `branchTree`, `branchFall`, `factoredTree`) | `phaseSteps` (`[dropEmptyLeaves]`, `phaseSteps_run`) | `tree::phase_tree` | `dropEmptyLeaves` (`tree::drop_empty`) |
| decision program, level 3 | `decisionCode3` | `decisionCodeSteps` (`[mergeActionStep]`) | `decision_code3` | `mergeActionStep` (`merge_action_step`, which calls `simplify::merge_action`) |
| full program, level 3 | `fullCode3` | `fullCodeSteps` (empty) | `full_code3` | none |
| both programs, level 4 (the assembled program) | `progCode` (called by `assembleProg`, `Exec/Authorizer.lean`) | `progSteps` (`[dropNopJumpsStep]`, `progSteps_run`, `OptPassesBytecode.lean`) | `prog_code` (called by `prog::compile_prog`) | `dropNopJumpsStep` (`drop_nop_jumps_step`, which calls `prog::drop_nop_jumps`) |
| decision program | `decisionCode` | the three above, with `index 0` and `lowerItems`, then `decisionCodeSteps` | `decision_code` | level 0 on each policy, `index 0`, level 1, `decision_path::lower_items`, level 3 |

`fullProg` and `decisionProg` (`Exec/Authorizer.lean`) call `fullCode` and `decisionCode`; in Rust,
`authorizer.rs` calls `full_code` and `decision_code`. Template blocks and `forbidsProg` call
`DecisionPath.codeOf` and `FullPath.codeOf` and run no sequence of levels 0 to 3. Every program, these
included, goes through `compileProg` and so through the level 4 sequence.

The equality of the two Lean statements is `fullPolicySteps_run`, `decisionPolicySteps_run` and
`decisionItemSteps_run` (`funext; rfl`). A different order in the list or in the function does not
prove. The properties of the sequences are `fullPolicySteps_sim`, `decisionPolicySteps_sim`,
`decisionItemSteps_sim` and `policiesAll_inv`; the end-to-end theorems use them in
`fullProg_inv`, `decisionProg_inv`, `isAuthorizedP_correct` and `decisionCode_ok`.

On the Rust side every step has the type `(envs, x) -> Result<x, CompileErr>`. The refinement theorems
are in `cedarc/verif/CedarcProofs/Steps.lean` and `Rewrite.lean`:

| Step or sequence | Rust function | Refinement theorem |
|---|---|---|
| `dedupConj` | `rewrite::dedup_conj` | `dedup_conj_rel`, `dedup_conj_refines` |
| `normStep` | `steps::norm_step` | `norm_step_rel`, `norm_step_refines` |
| `dropDominated` | `steps::drop_dominated` | `drop_dominated_rel`, `drop_dominated_refines` |
| `fullPolicySteps` | `steps::full_policy` | `full_policy_rel` |
| `decisionPolicySteps` | `steps::decision_policy` | `decision_policy_rel` |
| `decisionItemSteps` | `steps::decision_items` | `decision_items_rel` |
| `policiesAll` | `steps::full_policies`, `steps::decision_policies` | `full_policies_rel`, `decision_policies_rel` |
| `fullCode`, `decisionCode` | `steps::full_code`, `steps::decision_code` | `full_code_rel_steps`, `decision_code_rel_steps` (and `full_code_rel`, `decision_code_rel` against the `Step` lists) |
| `mergeActionStep` | `steps::merge_action_step` | `merge_action_step_refines` (from `merge_action_rel`) |
| `decisionCodeSteps`, `fullCodeSteps` | `steps::decision_code3`, `steps::full_code3` | `decision_code3_rel`, `full_code3_rel` |
| `phaseSteps` (`[dropEmptyLeaves]`), `phaseTree` | `tree::drop_empty`, `tree::phase_tree` | `drop_empty_rel`, `phase_tree_rel` (`CedarcProofs/Tree.lean`) |
| `dropNopJumpsStep`, `progSteps` | `steps::drop_nop_jumps_step`, `steps::prog_code` (`prog::drop_nop_jumps`, with `nop_at`, `prefix_counts`, `new_pos`, `remap_instr`, `remap_tbl`) | `drop_nop_jumps_step_refines`, `prog_code_rel` (`Steps.lean`), from `drop_nop_jumps_rel` (`Authorizer.lean`) |
| `lowerItems` | `decision_path::lower_items` | `decision_path_lower_items_rel` |
| `codeOfItems` (templates, `forbidsProg`) | `decision_path::code_of_items` | `decision_path_code_of_items_rel` |

A sequence is related to its Lean list with `Refines.seq`: it chains the refinement of the first
function with that of the second, and the arguments `s` and `t` have to be the `run` of the steps in the
order of the list. A Rust function that calls the steps in another order does not satisfy `IsSeq` for
that list, so the theorem does not typecheck. `rust_cedarc_policy_set_encoded` and its siblings
(`RustCompilerSoundness.lean`) do not mention the steps: `decision_prog_rel` and `full_prog_rel`
(`Pipeline.lean`) compose the two code theorems, and `compilePolicySetEncodedH` is the Lean function
that runs the sequences.

### 5.3 The parts of a step

A step has these parts in Lean:

1. The rewrite, a function in `spec/CedarcSpec/Exec/Rewrite.lean` (a `module`, `public def`), written as a
   structural recursion or one pass per loop, so that the Rust function can mirror it.
2. The `Step` in `spec/CedarcSpec/OptPasses.lean`, at the level it belongs to (`Level0 o`, `Level1 o`,
   `Level2 α` or `Level2P P`, `Level3`, `Level4`), with `run`, `inv` and `sim`. A level 0 step that does not
   compute the new typing is built with `retype`. A level 0 or 1 step that is valid for one observation has
   `.decision` in its type.
3. A position in the fixed sequence, once as a call in `spec/CedarcSpec/Exec/Steps.lean` (`fullPolicy`,
   `decisionPolicy`, `decisionItems`) and once in the matching list of `OptPasses.lean` (`fullPolicySteps`,
   `decisionPolicySteps`, `decisionItemSteps`). The `_run` theorem of the list closes by `rfl` only if the two
   orders agree.
4. The theorems that consume it: the transfer lemma of the level (§5.1) carries the step into the theorems about
   items, trees and code, and `PolicySim` and `ItemsSim` are what `policiesAll_inv`, `fullProg_inv` and
   `decisionProg_inv` consume.
5. A `#print axioms` guard for the function, the `Step` and each theorem in `spec/CedarcSpec/Axioms.lean`, which
   expects the axioms `propext`, `Classical.choice` and `Quot.sound` only.

In Rust:

1. The function in `cedarc/kernel/src/rewrite.rs`, of type `(envs: &Vec<Env>, x: X) -> Result<X, CompileErr>`, or a
   helper that a one-line wrapper in `steps.rs` calls, as `norm_step` and `drop_dominated` do. A loop has
   `invariant` and `decreases` clauses for Verus.
2. The call in the fixed function in `cedarc/kernel/src/steps.rs`, in the position of the Lean sequence. There is
   no list, enum or `dyn`.
3. An entry in `starts` of `cedarc/verif/scripts/extract.sh` when the function is a new entry point of the
   translation to `CedarcKernel/Types.lean` and `Funs.lean`.
4. `<name>_rel` in `cedarc/verif/CedarcProofs/Rewrite.lean`, against the Lean function, and
   `<name>_refines : RefinesStep REnvs R <Step> <rust fn>` in `CedarcProofs/Steps.lean`.
5. The driver theorem of the sequence in `CedarcProofs/Steps.lean`: `full_policy_seq` or `decision_policy_seq`
   (the `IsSeq` shape) and `full_policy_rel` or `decision_policy_rel` (`Refines.seq`), or `decision_items_rel`
   for level 1.
6. Guards for the new theorems in `cedarc/verif/CedarcProofs/Axioms.lean`.

The differential test `static_diff` (`cedarx-integration/tests/static_diff.rs`) compares the compiled policy sets of the Lean
and the Rust `cedarc` byte by byte, with `CEDARC_LEAN` set to the Lean `cedarc`.

### 5.4 An example: `dropDominated`

`dropDominated` is the step of level 1 (the items of a leaf) that the decision program runs.

- The rewrite is `Rewrite.dropDom` (`Exec/Rewrite.lean`): it drops an item when an earlier item has the same
  effect and scopes and a subset of its conditions.
- The `Step` is `dropDominated : Step (Level1 .decision)` (`OptPasses.lean`). Its type excludes the full program,
  and `dropDom_sub` and `dropDom_sublist` are among its lemmas.
- Its position is `decisionItemSteps` (the list `[dropDominated]`) and `decisionItems` (`Exec/Steps.lean`, the
  call `Rewrite.dropDom [] its`), and `decisionItemSteps_run` states that they agree.
- In Rust, `steps::drop_dominated` calls `drop_dom`. `drop_dominated_rel` (`CedarcProofs/Rewrite.lean`) relates
  it to `dropDom`, `drop_dominated_refines` (`CedarcProofs/Steps.lean`) states it as a `RefinesStep` of
  `dropDominated`, and `decision_items_rel` is the sequence theorem for level 1.
