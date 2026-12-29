# cedarc: the compiler from Cedar policy sets to bytecode — design

cedarc compiles a set of Cedar policies (static policies, templates and
links) for one schema to one program of the bytecode of
[`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md), with one block per template. The
program computes what the Cedar Lean spec
([`DESIGN.md` Definition 2](DESIGN.md#def-spec)) computes on every request that
conforms to an environment of the schema ([`DESIGN.md` Definition 9](DESIGN.md#def-conform)),
and this is proved (§11). The Lean implementation of the compiler is the
library `CedarcSpec` of the Lake package `spec/` and the executable
`Cli/Cedarc.lean`, called *the Lean `cedarc`* in this document. The Rust
`cedarc` ([`CEDARC_RUST.md`](CEDARC_RUST.md)) writes the same bytes, and its
kernel is proved to refine the Lean functions.

This document describes the Lean compiler as it is built (§1–§10), what is
proved about it (§11, §12) and its modules (§13). The shared
parts (the top-level theorems, the tests, the performance numbers, the module
layout of the package) are in [`DESIGN.md`](DESIGN.md). Lean paths are relative
to `spec/`; other paths are relative to the repository root. Definitions are
numbered through the document, and the Lean name of each defined object is
given with it. A bare "Definition n" is a definition of this document;
definitions of other documents are named with their document.
[`COMPILER_PASSES.md`](COMPILER_PASSES.md) divides the compiler into passes.

## Contents

1. [Overview](#1-overview)
2. [Request environments and typing](#2-request-environments-and-typing)
3. [The merged typing](#3-the-merged-typing)
4. [The expression compiler](#4-the-expression-compiler)
5. [Structured code](#5-structured-code)
6. [Classes of actions and groups of types](#6-classes-of-actions-and-groups-of-types)
7. [The full path](#7-the-full-path)
8. [The decision path](#8-the-decision-path)
9. [The assembler](#9-the-assembler)
10. [The compiled schema](#10-the-compiled-schema)
11. [Correctness](#11-correctness)
12. [The size of the generated code](#12-the-size-of-the-generated-code)
13. [Modules](#13-modules)

## 1. Overview

### 1.1 Input and output

The input is a policy set `ps : Policies` and a schema `schema : Schema` of the
Cedar Lean spec, and a *kind* of program (`Kind`, `CedarxSpec/Exec/Authorizer.lean`,
[`BYTECODE_DESIGN.md` Definition 2](BYTECODE_DESIGN.md#def-kind)):

- `.full`: the program computes Cedar's whole response (the decision, the
  determining policies and the erroring policies);
- `.decision`: the program computes the decision only.

The entry points are in `CedarcSpec/Exec/Authorizer.lean` (namespace `Cedarc`):

```
compilePolicySet ps schema kind (mode := .dispatch) : Except String PCompiledPolicySet
compileDecision ps schema : Except String PProg       -- the decision program, without the header
compilePolicySetEncoded ps schema kind md : Except String ByteArray   -- compilePolicySet, encoded with the metadata md
compileSetT inp schema kind (mode := .dispatch) : Except String PCompiledPolicySet
                                                       -- with templates and links (§1.4)
compilePolicySetEncodedT inp schema kind md ld : Except String ByteArray   -- compileSetT, encoded
compilePolicySetEncodedH inp schema kind md H : Except String ByteArray   -- what cedarc writes (§1.4)
compilePolicySetEncodedHC inp cs kind md H : Except String ByteArray      -- the same from a compiled schema cs (§1.4)
compileRelink H art cesc A R : Except String ByteArray -- cedarc relink (§1.4), Exec/Relink.lean
compileSchema schema : Except String CompiledSchema    -- the compiled schema (§10)
```

`compilePolicySet` returns a `PCompiledPolicySet`, an in-memory compiled policy set
([`BYTECODE_DESIGN.md` Definition 3](BYTECODE_DESIGN.md#def-pcps)): the kind, one packed program and the *header*, the
list of the policies' ids and effects. The program refers to a policy by its
position in `ps` only. The Lean `cedarc --full` and `cedarc --decision` write the
compiled policy set ([`BYTECODE_DESIGN.md` Definition 7](BYTECODE_DESIGN.md#def-cepa))
that `compilePolicySetEncodedH` returns with `H` the SHA-256 of `Cli/Sha256.lean`:
`compilePolicySetEncoded` on an input without templates and links that passes the four checks
below (`compilePolicySetEncodedH_static`), and otherwise `compilePolicySetEncodedT` with section 2
inserted and the links digest `H (Wire.linksDigestInput cps)`
(`compilePolicySetEncodedH_T`). Before `compileSetT`, `compilePolicySetEncodedH` checks, in this
order, that the size of the input is at most `2^30` (`Limits.inputSize`), that the schema has at
most `2^20` request environments (`Limits.environmentCount`), that the section ids of the
metadata are strictly increasing from 1 (`sectionsIncreasing`), and that no section of the
metadata has the id 2 of the link types section; [`GUARANTEES.md`](../GUARANTEES.md) §5 defines the
size and gives the messages. `cedarc --schema` writes the compiled schema
([`DESIGN.md` Definition 7](DESIGN.md#def-cesc)), and
`cedarc relink` changes the links of a compiled policy set (§1.4).
`compilePolicySetEncodedHC` is `compilePolicySetEncodedH` with the typing pass reading the
tables of a compiled schema `cs` in place of the schema (`cedarc --trusted-cesc`): when
`compileSchema schema = .ok cs` it returns what `compilePolicySetEncodedH` returns on `schema`
(`compilePolicySetEncodedHC_eq`, `Thm/SchemaDecompile.lean`; [`DESIGN.md`](DESIGN.md) §4.1). `cedarc` does not check
that `cs` comes from `compileSchema`: the theorem takes it as a hypothesis (`FromCompileSchema`,
`Exec/Provenance.lean`, [`GUARANTEES.md`](../GUARANTEES.md)).
`compilePolicySet` and `compileSetT` succeed on the policy sets of §1.3 and §1.4. The
encoders (`compilePolicySetEncoded`, `compilePolicySetEncodedT`, `compilePolicySetEncodedH`) can fail on
top of that, on the limits of [`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §4.5.
The runtimes do not read the schema or the policies: what they use of the schema is in
the compiled schema and in the compiled policy set.

### 1.2 Passes

    policy set ps, schema
      │  check and type: typePolicies, one pass (§3): the schema is well formed, every
      │  policy names declared entities (checkEntities), and every policy typechecks in every
      │  environment (mergedIn); one merged typing per policy,
      │  impossiblePolicy ok                                            Exec/Policy.lean, Exec/MergedTyping.lean
      │  normalize: normMerged (the policy, with its conjuncts nested to the right
      │  where that shares a read, §4.4), its typing rewritten with it   Exec/Normalize.lean
      ▼
    items: (position, policy, merged typing)
      │  the full path (§7), in a mode (plain | dispatch)               Exec/FullPath.lean
      │  the decision path (§8)                                         Exec/DecisionPath.lean
      │    specialize: items restricted to the environments of a leaf   (restrictItem, classTyping, falseEverywhere)
      │    dispatch: the tree on the action, the types, the UIDs        (Exec/Tree.lean, dispatchTree, decisionTree)
      │    schedule: the order of the items of a leaf, early exit       Exec/Schedule.lean
      │    structure: items to blocks and handlers                      Exec/Structure.lean
      ▼
    structured code IR.Code (§5)                                   Exec/IR.lean
      │  lower: the assembler (§9)                                 Exec/Assemble.lean
      │  select: each expression by compileExpr (§4)               Exec/Compiler.lean
      ▼
    bytecode Instr and its literal table, CompiledProg             CedarxSpec/Exec/Bytecode.lean
      │  pack: attribute hints resolved, packed (BYTECODE_DESIGN.md)   Exec/Authorizer.lean
      │  encode: the compiled policy set                           CedarxSpec/Exec/Wire.lean
      ▼
    PProg, and the bytes of the compiled policy set                CedarxSpec/Exec/Wire.lean

A *compilation path* ([`COMPILER_PASSES.md` Definition 1](COMPILER_PASSES.md#def-path); the
full path, the decision path) decides which policies a program
evaluates, in which order and under which tests on the request, in the passes `specialize`,
`dispatch`, `schedule` and `structure` ([`COMPILER_PASSES.md`](COMPILER_PASSES.md) §2); it writes the program as structured code
(§5), whose leaves are Cedar expressions. The *expression compiler* turns each
leaf into instructions, and the *assembler* lowers the structured code around
them to jumps. Each of the three is proved against its own semantics (§11).

The rewrites of the optimization steps ([`COMPILER_PASSES.md`](COMPILER_PASSES.md) §5) run
inside this pipeline: `dedupConj` and `normStep` on each policy with its typing (the
`normalize` line above is `normStep`), `dropDominated` on the items of the decision path,
`dropEmptyLeaves` on the phases of a leaf, `mergeAction` on the code of the decision path (§8) and
`dropNopJumps` on the assembled program. Each has a theorem that it keeps the meaning
of its level.

### 1.3 Scope

Static policies, templates and links (§1.4, `DESIGN.md` §9). Every extension
is supported (decimal, datetime, duration, IP addresses). `compilePolicySet`
and `compileDecision` accept exactly the policy sets that `validatePolicies`
accepts with a well-formed, non-vacuous schema, that is, a schema with at least one request
environment (`accepted_compiles`,
`accepted_compiles_decision`, `compiles_accepted`, `compileDecision_accepted`,
§11.2): they run the typing pass `typePolicies` before anything else, and it is the only
check the compiler makes of the policies (the schema is well formed, `checkEntities`, and
`typecheckPolicy` in every environment, as `mergedIn`). The compiler does not run Cedar's
validator: `validatePolicies` is defined for the theorems only (`Thm/Compilation/Spec.lean`). It
is Cedar's `validate` with the `impossiblePolicy` error accepted (`validatePolicy_iff`), as
cedar-policy does (it only warns), and `typePolicies` accepts a set exactly when the schema is well
formed and `validatePolicies` accepts it (`typePolicies_accepted`, `typePolicies_ok_of_accepted`,
`validatePolicy_ok_iff_typechecks`). A policy typed `false` in every environment is therefore
compiled, and evaluated as Cedar evaluates it (§7, `falseEverywhere`).

### 1.4 Templates

The input with templates is a `TInput` (`Exec/TInput.lean`): `statics`,
`templates` (`TemplateID × Template`) and `links` (Cedar's
`TemplateLinkedPolicy`). `cedarc` builds it from the protobuf `PolicySet` with
`TInput.ofProto` (`CedarxProto/TInput.lean`): a link whose id equals its
template id is a static policy (Cedar's convention), linked in input order;
every other template is a template, compiled even when it has no link; the
other links are links. `TInput.linked` links each link to the first template of
its id with `Template.link?`, and fails if there is none or a slot is unbound.

`compileSetT inp schema kind mode` (`Exec/Authorizer.lean`):

1. the static policies are typed once (`typePolicies`) and compiled as
   `compilePolicySet inp.statics schema kind mode` does (`compileTyped`), so the static program
   and its errors come first and are those of the static policies alone
   (`compileSetT_main`);
2. for each template, `hasSlot` (`Exec/Authorizer.lean`: the principal or the
   resource scope has a slot), or the error `template <id> has no slot`, then the limit
   `slotCandidatesFit` on a template with two slots (`GUARANTEES.md` §5), then
   `hasValidLink` (`Exec/Template.lean`), or the error
   `template <id> has no valid link`. The links section has no encoding for a
   template without a slot (both decoders reject two slot tests `none`).
   cedar-policy's text API rejects such a template (`ExpectedTemplate`), but
   its protobuf decode of a `PolicySet` does not, so it can reach `cedarc`.
   `hasValidLink t schema` computes
   `templateInfo t` once and tries `linkValidWith` on every slot environment
   over `slotCandidates schema`: for each declared entity type that is not an
   enumeration one uid with an eid used nowhere in the schema (`freshEid`),
   every member of each enumeration, and every action uid. A template with two
   slots tries every pair. `hasValidLink_iff`: it holds iff some slot
   environment passes `linkValid`, since validity depends on a slot uid only
   through `slotUIDValid` and its entity type, and each valid uid has a
   candidate of the same type;
3. `inp.linked`, then `linkValidWith` on each link with its template's
   `templateInfo` (error `link <id> is not valid`);
4. without templates, the result of step 1. With templates, a block per
   template (`compileTemplate`), a row per link (`linkRow`: the template index
   and the slot uids, principal first), the links appended to the header with
   their template's effect, and on `.decision` the forbids program
   (`forbidsProg`: `DecisionPath.codeOf` over every environment of the static forbids
   with their effect set to `permit`, with the typings the pass returned).

The block of a template is compiled from `trueified id t` (the template with
its slot tests replaced by `true`, [`DESIGN.md` Definition 17](DESIGN.md#def-failenvs)) over `envsLive t
schema`, the environments of the schema in which `trueified default t`
typechecks, read off the root results `rootTypes` returns (one walk over all environments,
§3; `liveEnvsOf`: the complement of `failEnvsOf`). On `.full`, `templateBlock` is `FullPath.codeOf envsLive mode
[normMerged (trueified id t) m]` with `m ← mergedIn (trueified id t) envsLive`, one
result slot; on `.decision`, `templateDecisionBlock` is `DecisionPath.codeOf envsLive
[normMerged p m]` with `p` the `trueified id t` with effect `permit` and `m ← mergedIn p envsLive`,
`1` iff it is satisfied. The trueified template goes through `normMerged` (§4) as the static
policies do in `fullProg` and `decisionProg`: its reads are shared the same way, and the
compiler's left-path searches (`unshared_len`) stay short on a long condition. `normMerged_inv`
holds for any list of environments, so the policy compiled is `Normed` and evaluates as the
trueified template (`Normed.eval`, `isAuthorized_normed`). Both paths are proved for any list
of environments (`FullPath.codeOf_exec`, `DecisionPath.codeOf_exec`), so the blocks reuse their proofs. The
template check is the same typing, on the environments of the trueified form (`failEnvs`,
`envsLive`: `checkRoot` on the roots of `rootTypes`); `typePolicies` cannot be used there,
because a template that fails in some environment is valid, and its block is built over the
others. `linkValid` also needs what `validatePolicy` has beyond typing, `checkEntities` on the
trueified form and on the slot uids (`templateInfo`, `slotsValid`), and nothing else. A request of an
environment of `failEnvs t` never reaches the block of a valid link: there
`slotFF` holds, so one of the link's slot tests is false
(`live_not_failEnvs`), and the runtime runs a block only for a link whose tests
hold.

The static policies keep the per-environment pruning of §7 and §8 as without
templates: their program is `compilePolicySet`'s (`compileSetT_main`), and an
input without templates and links gives the bytes of `compilePolicySetEncoded`
(`compilePolicySetEncodedT_static`). `compilesT_accepted` and `acceptedT_compiles`
state which inputs `compileSetT` accepts: a well-formed schema with a request environment,
`validatePolicies` on the
static policies, `hasSlot` and `hasValidLink` on every template, and every link linking to a
policy that `validatePolicy` accepts.

`compilePolicySetEncodedH` inserts the link types section, section 2
(`linkTypesSection`, `BYTECODE_DESIGN.md` §4.4), into the sections of the metadata of a set
with templates, after the sections with an id below 2 and before the others (`withLinkTypes`);
the section holds, per template, its slot ids and `linkTypes t schema`, the slot-type
signatures with which a link passes the type part of `linkValid`
(`linkTypes_iff`). It runs `linkValidWith` on every slot environment over
`typeCandidates`, one valid candidate uid per entity type.

`compileRelink H art cesc A R` (`Exec/Relink.lean`, `cedarc relink`) reads
the compiled policy set apart (`splitPolicySet`, with the reader of `Exec/Read.lean`) into
the metadata, the header, the kind, the main program as bytes, and the links
section as the digest, the templates with their block bytes, the rows and the
forbids program. It reads section 2 (`decodeLinkTypes`) and the compiled schema
(`Schema.decodeSchema`, `Exec/SchemaDecode.lean`), checks the schema id, the
removed ids and the added ids, checks each added link with section 2 and
`uidValidIn` (`addedRow`), and writes the header, the links section and the
digest of the new rows; the programs are copied. `compileRelink_eq`
(`Thm/Relink.lean`, [`DESIGN.md`](DESIGN.md) §3.1) states that `compileRelink H art cesc A R`
returns `out` exactly when `compilePolicySetEncodedH` on the relinked input `I.relinked A R` returns `out`,
under these hypotheses: `art` is what `compilePolicySetEncodedH` wrote for an input `I` with
templates (`I.templates ≠ []`) and a metadata with no section (`md.sections = []`); `cesc`
is the encoding, with the schema id of `md`, of the compiled schema of the same schema;
every removed id is the id of a link of `I` (`RemovesLinks I R`); and the ids of the added
links are pairwise distinct and none is the id of a static policy, of a template or of a
link that stays (`FreshIds I R A`).

## 2. Request environments and typing

This section fixes the vocabulary of the rest of the document: what a request
environment is, and what it means for an expression to be typed `true` over a
set of environments.

<a id="def-env"></a>
**Definition 1 (Request environment).** A *request environment* (Cedar's
`TypeEnv`) is a triple `env = (ets, acts, reqty)` of the entity schema, the
action schema, and a request type `reqty = (principal, action, resource,
context)`, where `principal` and `resource` are entity types, `action` is the
UID of an action, and `context` is a record type. The environments of a schema
are

    schema.environments = [ (schema.ets, schema.acts, (P, a, R, ctx a))
                            | (a, entry) ∈ schema.acts, P ∈ entry.appliesToPrincipal,
                              R ∈ entry.appliesToResource ]

one per action UID `a` of the schema and per pair of a principal entity type
and a resource entity type in the `appliesTo` of `a`. All environments of a
schema share `ets` and `acts`. A request `req` with entities `es` is *of*
`env` when `InstanceOfWellFormedEnvironment req es env` holds; this is Cedar's
statement that the request and the entities conform to `env`. We write `envs`
for a list of environments and `E` for the length of `schema.environments`.

<a id="def-var-type"></a>
**Definition 2 (Type of a request variable).** For `v` one of `principal`,
`action`, `resource`, the *type of `v` in `env`* (`IR.varType v env`) is
`env.reqty.principal`, the entity type of `env.reqty.action`, or
`env.reqty.resource`.

Cedar's typechecker types an expression in one environment: `typeOf x c env`
types `x` under the capabilities `c`, after `typecheckPolicy` substitutes the
environment's action UID for the variable `action`.

<a id="def-typed"></a>
**Definition 3 (Typed `true` and `false`).** The *type of `x` in `env`*
(`Merged.typeIn env x`) is the `CedarType` that `typeOf` returns on `x` with
`env`'s action substituted and no capabilities, or nothing if `typeOf` fails.
`typeIn` computes it with the compiler's walk of §3 on the one environment, not with
`typeOf` (`Proof.Merged.typeIn_eq` states that the two agree). `x` is *typed `true`* (`false`) *over* `envs` when its type in every `env ∈
envs` is the singleton boolean type `.bool .tt` (`.bool .ff`) (`Merged.isTT`,
`Merged.isFF`).

By Cedar's `type_of_is_sound`, an expression typed `false` in `env` evaluates,
on a request of `env`, to `false` or to an error, and an expression typed
`true` to `true` or to an error. The errors it may raise are those the typing
does not rule out: a missing entity, an extension error, an arithmetic
overflow, and a missing attribute where the typing allows it. The next
definition picks out expressions that raise none of them.

<a id="def-safe"></a>
**Definition 4 (Safe typing).** A typed expression `tx`, the first component of
what `typeOf` returns, is *safe* (`safeT`, `Exec/Safe.lean`) when none of its
nodes can raise `entityDoesNotExist`, `extensionError` or `arithBoundsError`:

- it has no arithmetic (`add`, `sub`, `mul`, `neg`) and no `getTag` (`hasTag` is safe);
- it reads an attribute `e.a` only when `e` is safe and typed with a record
  type, not an entity type. An entity attribute read raises
  `entityDoesNotExist` when the entity is not in the store, and a request of an
  environment does not say that it is. A record that is in the request (`context`,
  and the records inside it) or built by a record literal needs no store.
  `has` is safe on any safe operand;
- its extension calls are those that raise nothing but `typeError`: the
  comparisons of decimals, the tests of IP addresses (`isIpv4`, `isInRange`, …),
  the conversions of durations (`toDays`, …) and `toTime`, and the
  constructors `decimal`, `ip`, `datetime` and `duration` on a string literal
  that they parse (`safeCall`). `offset`, `durationSince` and `toDate` can
  overflow;
- set and record literals are safe when their elements are.

Where the block of a policy decides whether it needs an error handler, the entity reads that
an earlier conjunct guards count as safe too (`safeTC`, `Exec/Safe.lean`). In `x has a && x.a == 1` the read runs only if `x has a`
evaluated to `true`, and `has` is `true` only if `x` is a record, or an entity in the store,
that has `a`. `safeTC caps` takes the reads in `caps` as safe, checks the right operand of
`&&` and the `then` branch of `if` under the `has` tests of the left operand and of the
condition (`guardsT`: a `has`, or a conjunction of them), and is `safeT` otherwise. The folding
of decided booleans (`foldB`) still uses `safeT`. `readsT tx` (`Exec/Safe.lean`) lists the
entity reads of `tx` that no `has` inside `tx` guards, or is `none` where `tx` has an operation or
call `safeT` rejects; `safeTC caps tx` holds exactly when some list is returned and all its reads
are in `caps` (`safeTC_reads`), so `safeTC [] tx` is `readsT tx = some []`. The merged typing
stores `readsT` and `guardsT` (§3), not `tx`. `safeTC_noErr` (`Thm/Compiler/SafeGuard.lean`)
is the lemma: `GuardsHold` says that each guarded expression evaluated to a value with the
attribute in the strict lookup `Entities.attrs`, which `eval_true_guards` gets from the
evaluation of the guard.

A safe typing raises at most `typeError` and a missing attribute of a record
(`Thm/Compiler/Safe.lean`, `safeT_noErr`), and both are ruled out by the typing.
Hence if `typeOf` returns a safe typing `tx` for `x` in `env`, and `tx` is typed
`true` (`false`), then `x` evaluates to `true` (`false`) on every request of `env`
(`bool_value`).

Safety is a property of the typing, not of the expression, in two ways. First,
`typeOf` returns the typed left operand alone for `false && b` and `true || b`,
and the typed branch alone for `if c`, when `c` is typed: the typing of the
part of the expression it did not consult is not in `tx`, and so is not
required to be safe. Second, the typing says which attribute reads are on
records. The proof does not recurse on the typing: `type_of_preserves_evaluation_results`
gives `evaluate x = evaluate tx.toExpr` and `typechecked_is_well_typed_after_lifting`
gives `TypedExpr.WellTyped` for `tx` with its bool types lifted (which does not
change whether a type is a record); `safeT_noErr` is an induction on `tx` that uses
`well_typed_is_sound` at attribute reads, to know that a value of a record type
is a record.

<a id="def-status"></a>
**Definition 5 (Status of a policy).** The *status* of an expression `x` on a
request (`IR.stat`) is `1` if `x` evaluates to `true`, `0` if it evaluates to
any other value, and `errStatus e` if it raises the error `e`
(`entityDoesNotExist` 2, `attrDoesNotExist` 3, `tagDoesNotExist` 4,
`typeError` 5, `arithBoundsError` 6, `extensionError` 7). The status of a
policy `p` is the status of `p.toExpr`. Cedar's response is a function of the
statuses and the effects of the policies (`responseOf_stat`).

`p.toExpr` is `principal-scope && (action-scope && (resource-scope &&
condition))`; the scope `principal` (and `action`, `resource`) and an empty
condition are the literal `true`. A scope never raises an error.

## 3. The merged typing

Both paths compile a policy once for many environments, so the code
generator needs the typing of `p.toExpr` in all of them at once. Cedar's typed
expressions (`TypedExpr`) cannot be merged node by node: in each environment
`action` is a different literal, `typeOfAnd` returns only the typed left
operand when it is typed `false` (`typeOfOr` the same for `true`), and
`typeOfIf` replaces a dead branch by the live one. So the compiler types
`p.toExpr` itself, in every environment, with the shape of `p.toExpr` kept
(`Exec/MergedTyping.lean`).

<a id="def-atree"></a>
**Definition 6 (Typing tree).** The *typing tree* of `x` in `env` under
capabilities `c` (`Merged.atype env x c : ATree`) has the shape of `x`. Each
node holds `some r`, where `r` is the result `typeOf` returns at that node
(errors included), or `none` when `typeOf` does not consult the node in `env`.
`atype` follows the recursion of `typeOf` and calls the same combinators
(`typeOfIf`, `typeOfAnd`, `typeOfBinaryApp`, …) on the results of its
children. The nodes `typeOf` does not consult are the right operand of `&&`
when the left one is typed `false`, that of `||` when it is typed `true`, and
the `else` (`then`) branch of an `if` whose condition is typed `true`
(`false`). `atype` is the specification of the typing: the theorems are stated
with it, and the compiler does not run it (it runs `atypeAll`, below).

<a id="def-mexpr"></a>
**Definition 7 (Merged typing).** A *merged typing* `m : Merged.MTypedExpr` of `x`
over `envs` has the constructors of `Expr`, and each node carries one
*annotation* per environment of `envs`, the slim form of the node of that
environment's typing tree (`Merged.merge x ts`, which stores `ATree.sann`). A
node is *dead in `env`* when its annotation for `env` is `none`, and *dead
everywhere* (`MTypedExpr.deadEverywhere`) when it is dead in every environment.
`Merged.MTypedExpr.untyped m` is the expression `m` is a typing of. `mergeIn envs x` is the
merged typing of `x` over `envs` from empty capabilities.

An annotation is a `Merged.Ann = Option (Except Unit Slim)`: `none` for a dead
node, `.error ()` for a type error, and otherwise `slimT tx` of the typed
expression `tx` that `typeOf` returns at the node (`slimRes`, `slimAnn`). `Slim`
holds what the passes after the typing read: `ty`, the type `tx.typeOf`
(`Compiler.annIs`, `attrHint`, `DecisionPath.annFF`); `safe`, `safeT tx`
(`Compiler.annIs`, Definition [8](#def-decided)); `reads`, `readsT tx`
(`Pass.annSafe` is `reads = some []`, which is `safeTC [] tx`); and `guards`,
`guardsT tx`. The error value and the capabilities are dropped: no pass reads
them. `reads` and `guards` are there for `Normalize` (below), which builds new
`&&` nodes: `safeTC [] tx` of `a && b` is `safeTC [] tx_a && safeTC (guardsT tx_a) tx_b`,
which the two `safe` bits of the operands do not determine (`x has a && x.a`).
`andSlim` and `notSlim` compute the slim annotation of `a && b` and `!a` from
those of the operands, as `typeOfAnd` and `typeOfUnaryApp .not` compute the
result (`slimRes_typeOfAnd`, `slimRes_not`). An annotation does not
hold the whole `ResultType`, so a node does not hold the typed expression of its subtree
([`COMPILER_PASSES.md`](COMPILER_PASSES.md) §2.1).

*The dead branch of a constant-guard `if`.* A typed expression `tx : TypedExpr` is the tree
that `typeOf` returns for a source expression, with a type on each node. `typeOfIf (tx₁, c₁) r₂ r₃`
types `if c then t else e`. When the condition has type `tt` (always `true`), it types only
`t` and returns `.ite tx₁ tx₂ tx₂ _`; when it has type `ff` (always `false`), it types only
`e` and returns `.ite tx₁ tx₃ tx₃ _`. So cedar-spec and cedar-policy put the live branch in the
typed tree twice, and a tree that contains k nested `if`s with such a guard has 2^k leaves when
read as a tree, although it shares memory and the source expression has size linear in k.
`readsT` and `safeTC` (§2) recurse over the typed tree. For a `tt` guard they now read the
condition and the `then` copy only (`readsT` is `andReads (readsT c) (readsT t) (guardsT c)`), and
for a `ff` guard the condition and the `else` copy (`catReads (readsT c) (readsT e)`). The Rust
mirrors are `ite_slim_tt` and `ite_slim_ff` (`cedarc/kernel/src/comb.rs`); `ite_slim` stays for a
condition of type `anyBool`. With this the reads of a node are at most the size of the node, which
the totality proof of the Rust typing needs. The dead copy can be ignored because the dead branch
is never evaluated: a condition typed `tt` evaluates to `true` or raises one of the three errors
that `safeTC` already excludes (`typeOf_constOK`, `Thm/Compiler/SafeGuard.lean`; it says that a
`tt` condition does not evaluate to `false` and a `ff` condition does not evaluate to `true`).
One consequence: a policy whose live branch reads an attribute that only a constant-`true` `has`
guards can now be safe, where the old `readsT` counted that read twice with the guard missing in
one copy. The compiled policy sets of the corpora and benches did not change (`compare.sh`, 0 of 57 cases
differ in bytes); a policy of that shape could change bytes with the same decisions. The compiled policy set
format stays version 1.

The compiler does not build a typing tree per environment and merge them. It
runs one walk over all environments, `Merged.atypeAll x sts`, which builds the
`MTypedExpr` directly. `sts` has one entry per environment, `(env, none)` if the
node is dead there, otherwise `(env, some (y, c))` with `y` the node's
expression with `env`'s action substituted and `c` the capabilities (`AIn`).
At each node the walk computes the children's entries (`downE`; `ffIn` for the
right operand of `&&` and the `then` branch, dead where the first child is an
error or typed `false`, under `c ∪ c₁`; `ttIn` for `||` and the `else`
branch), recurses, and calls per environment the combinator `atype` calls, on
the children's results and the children of `y` (`kid0E`, `kid1E`, `elemsE`,
…). It returns the `MTypedExpr` and the full result of the node per environment,
which the parent's combinator consumes. Sets, records and calls keep one list
of element results per environment. The action is substituted once per
environment, at the root: `substituteAction` replaces only the `action` leaves,
so `y` has the shape of `x`. The combinators need the substituted subexpressions, not `x`'s: the
capability keys `(x, .attr a)` that `typeOfHasAttr` and `typeOfGetAttr` build
and look up are whole expressions, and `atype_agrees` equates them with those
of `typeOf` on the substituted expression. `atypeAll_merge` states that the
walk is `merge` of the per-environment `atype` (§11.1).

The typing of a node depends on few of the fields of an environment. Every combinator
`atype` calls reads the entity types and actions of the schema, which are the same in all
environments of `schema.environments`, and the request-type fields (principal, action,
resource, context) that the `var` leaves under the node name (`varsOf x : VarSet`, four booleans).
`atype_congr` states that `atype env x c = atype env' x c` when the two environments agree on the
fields of `varsOf x` (`projAgree`), with one lemma per combinator
(`typeOfLit_env_congr`, `typeOfVar_proj_congr`, `typeOfBinaryApp_env_congr`,
`typeOfHasAttr_env_congr`, `typeOfGetAttr_env_congr`, `typeOfExtHasAttr_env_congr`) and
`subst_congr` for the substituted action.

<a id="def-env-class"></a>
We say that two live entries of a node are in the same *environment class* when their
environments agree on `varsOf x` and their capabilities are equal; all dead entries are one class.
`groupFirstFit keys` numbers the classes in order of first occurrence (an entry's class is the
first earlier entry with an equal key). `canonTab envs` gives, for each of the 16 `VarSet`s and
each environment, the position of the first environment that agrees with it on those fields, so
that the key of an entry is a number and the capabilities.

`Merged.atypeC canon x sts idx mem` is the walk `atypeAll` runs on classes. Its table `sts` has one
entry per class of the parent, `idx` the position of each entry's environment in `envs`, and `mem`
maps each environment to its entry. At each node `group` partitions the entries by class, the
combinators run once per class, the children receive the class table, and the annotation of the
node is built for all environments from `mem` (`classAnns`), so every node is expanded once and
the passes after the typing see the same `MTypedExpr` as before. The root (`typeAllC`) groups the
environments by `varsOf x` and substitutes the action once per class. `atypeC_eq` states that
`atypeC` on a table that is faithful to the environments equals `atypeAll` on all of them,
expanded with `mem`, and `mergedInC_eq` that `mergedInC canon p schema` is `mergedIn p
schema.environments`, with `canon = canonTab schema.environments`. `typePolicies` calls `mergedInC`;
`mergedIn` and `atypeAll` stay as the reference and for the retyping paths, which take arbitrary
environment lists.

The Rust kernel has the same functions (`classes.rs`: `vtree_of`, `env_ids`, `canon_tab`,
`group_first_fit`; `walk_c.rs`: `atype_all_c`; `typing.rs`: `merged_in_all_c`). `vtree_of` computes
`varsOf` of every node once per policy. `env_ids` gives each distinct value of a request-type field a
number, so the key of an entry is compared as integers. The refinement theorems are
`atype_all_c_rel`, `group_first_fit_rel`, `canon_tab_rel`, `merged_in_all_c_rel`, and
`type_policies_rel` states that the kernel's `type_policies` is `typePolicies`.

`mergedIn p envs` (`Exec/Policy.lean`) types `p` in all environments of `envs`
with one call of `atypeAll` (`typeAllIn`, from `subst env p.toExpr` and empty
capabilities in each), and fails where `typecheckPolicy` would: `checkRoot`
on each root result, in the order of `envs`, fails if the root is not typed as
a boolean or is an error, with the same message. On its own it accepts
some policies `validate` rejects: those that name an unknown entity type or
action only where `typeOf` does not look (`checkEntities`), and those typed
`false` in every environment (`impossiblePolicy`). The typing pass
`typePolicies ps schema` is the one check of a policy set (§1.3): the schema is well formed
(`Schema.validateWellFormed`, which the theorems and the typing assume), every policy passes
`checkEntities`, which rejects the first kind, the schema has a request environment
(`Cedarc.Schema.noEnvironmentError` otherwise), and `mergedIn p schema.environments` succeeds for
every policy, which accepts the second. It returns the merged typings in the order of the
policies, and `fullProg`, `decisionProg` and `forbidsProg` take them as an argument, so no pass
after it types a policy again (`normMerged` below rewrites the typing along with the policy).

`normMerged p m` (`Exec/Normalize.lean`), with `m` the merged typing of `p`, is what
`fullProg`, `decisionProg` and the template blocks (`templateBlock`, `templateDecisionBlock`, on
the trueified template) use in place of the pair `(p, m)`. It cannot fail. If a conjunct of a condition of `p` has a node on its leftmost path that
a later conjunct contains and that costs at least five (`candE`, `costE`), it nests the
conjuncts from that one to the right (`rassocBody`: `P && A && B && C` becomes
`P && (A && (B && C))`, `P` staying where it is), and the item is the rewritten policy `p'`
(`rassocPolicy`) with the typing `rassocPolicyM p m`, which is the merged typing of `p'`
(`normMerged_typed`, below). `&&` is associative in Cedar's evaluator (`eval_and_assoc`), so `p'`
evaluates as `p` on every request and has the same id, effect and number of nodes
(`Normed`, `isAuthorized_normed`, `Thm/Authorization/Normalize.lean`). The reason is in §4.4:
`compileAt` shares only a subexpression of the leftmost path of a node, so in a condition
nested to the left each conjunct after the first is compiled alone and a read that two of them
make is made twice.

The typing of `p'` is computed from `m` without running `typeOf`. `rassocAt i b` turns
`(a && b) && c` into `a && (b && c)` at the root of `b` a number of times (`rassocCount`), and
its typing `rassocAtM i b` does the same on `m` (`rotR`): the typing of each conjunct is kept, and
the annotations of the `&&` nodes it builds are computed by `andM` from those of their operands,
with `andSlim`, the slim form of `typeOfAnd` that `Merged.atype` uses. The `&&` and `!` nodes above
the body, up to the root of the policy, are rebuilt the same way (`andR`, `notR`, `condsM`,
`policyM`, with `notSlim` for `!`), since their annotations depend on those of the body. The conjuncts can keep their typings
because each one is typed under the same capabilities in the two forms: `c` in
`(a && b) && c` is typed under `cap ∪ (c_a ∪ c_b)` and in `a && (b && c)` under
`(cap ∪ c_a) ∪ c_b`, and `∪` on capabilities (`List.union`) is associative as lists
(`union_assoc`); where `a` or `b` is typed `false`, `c` is dead in both. The result type is the
same because `&&` on `ff`, `tt` and `anyBool` is associative (`andS_assoc`). The two forms differ
where `a` is not a boolean: then `c` is dead in one form and typed in the other, but the
policy does not typecheck, so `typePolicies` has already rejected it. `mergedIn_typed`
(`Thm/Authorization/NormalizeTyped.lean`) proves it: if `mergedIn p envs = .ok m`, then
`mergedIn (rassocPolicy p) envs = .ok (rassocPolicyM p m)`, and the same for `splitPolicy k`
and `splitPolicyM k`; `normMerged_typed` is the two stages together.

`normMerged` has a second stage, for the blocks of §7 and §8, which evaluate the leading
conjuncts of a policy that cannot raise an error before the error handler (`peel`), along the
right spine of the policy's expression. A condition `a && b && c` is nested to the left,
`(a && b) && c`, so with `a` safe and `b` not, `a` is not on the right spine. From the typing
`m` of the policy the second stage counts the conjuncts of the left spine of the first
condition (if it is a `when`) and the longest prefix of them whose typing is safe
(`spineSafe`, `safeAnns`, Definition [4](#def-safe)); if that prefix is not empty and at least two
conjuncts follow it, `cutIdx` returns its length `k` and `splitPolicy k` nests the others to
the right: `(a && b) && c` with `a` safe becomes `a && (b && c)`, which is `rassocAt k` on the body,
and its typing is `rassocAtM k` on that of the body (`splitPolicyM`), the same function as for the
first stage. `Normed p q` says that `q = rassocPolicy p` or `q = splitPolicy k (rassocPolicy p)` for some `k`
(`g_splitPolicy`: the same evaluation and the same number of nodes, from the associativity of `&&`). Where the prefix is
all but the last conjunct the body is already `(a && b) && c` with the prefix as its left
operand, which `peel` takes whole, and nothing is rewritten. `normMerged` does not type a
policy: the typing pass is the only place where a policy of a static set is typed.

`Merged.restrict keep m` filters every annotation list of `m` to the positions
where the list `keep` of booleans is `true`. It is the merged typing over the
sublist of the environments at those positions, without running `typeOf`:
`restrict_merge` says that `restrict keep (merge x ts) = merge x (pick keep ts)`
for any list `ts` of trees, and `restrict_merge_filter` that for `ts = envs.map f`
and the mask of a predicate `k`, `pick` is `envs.filter k`. The full path
uses it to type a policy over the environments of a class of actions
(Definition [23](#def-decides-scope)). `MTypedExpr.untyped (restrict keep m) = MTypedExpr.untyped m`.

`atype_agrees` (§11.1) states that the root of each typing tree is what
`typeOf` returns. The code generator reads the annotations in two places only
(§4): the folding of decided booleans, and the attribute hints. For every other
node the code depends on the constructor only, and the VM never receives a
type.

## 4. The expression compiler

`compileExpr lits base m` (`Exec/Compiler.lean`; `compileAt` in the namespace
`Cedarc.Compiler`) compiles one merged typing `m` to a list of `Instr`, whose
first instruction sits at the absolute index `base`, and extends the literal
table `lits` with the strings, UIDs and IP addresses the code pushes. The
bytecode `Instr` is described in [`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §2.
One code serves every environment of `m`: `action` is loaded from the request
(`loadVar .action`), not taken from the environment.

### 4.1 Nodes decided by the typing

<a id="def-decided"></a>
**Definition 8 (Decided boolean).** A node `m` *decides* the boolean `b`
(`foldB m = some b`) when each annotation of `m` is either `none` or a safe
typing (Definition [4](#def-safe)) whose type is `.bool .tt` (for `b = true`) or
`.bool .ff` (for `b = false`) (`annIs b`, which reads the `safe` and `ty` fields of the
annotation, §3).

`compileAt` emits, before anything else:

- for a node dead everywhere, `raise .typeError`. No request of the schema
  reaches it, and it need not be compilable: a validated policy may hold
  `decimal(context.s)` under `false && …`;
- for a node that decides `b`, `pushBool b`. By Definition [4](#def-safe) it
  evaluates to `b` on every request of every environment that evaluates it.
  `principal is User` decides `true` over the environments whose principal
  type is `User`.

`isTrue m` holds when `m` is the literal `true` or decides `true`, and
`isFalse m` when it is the literal `false` or decides `false`. `and a b` with
`isTrue a` compiles to the code of `b`, and with `isTrue b` to the code of `a`;
`or a b` with `isFalse a` compiles to the code of `b`, and with `isFalse b` to
the code of `a`. Where the other side is a boolean, the two evaluate alike;
where it is not, Cedar returns `typeError`, which the correctness theorem does
not ask the code to reproduce (§11.3). `if c then a else b` with `isTrue c`
compiles to the code of `a`, and with `isFalse c` to the code of `b`; they
evaluate alike whatever `a` and `b` are, and the branch not taken is not
compiled. A node dead everywhere has only `none` annotations, so `foldB` gives
`some true` for it (and `isFalse` fails). No request that evaluates its parent
evaluates it; `a && b` with `b` dead everywhere is live only where `a` is typed
`false`, and compiles to the code of `a`. The scopes of
`p.toExpr` that are `true` cost no instruction.

### 4.2 Jumping code

<a id="def-jumping"></a>
**Definition 9 (Jumping code).** The *jumping code* of a condition `c` to the
target `l` on the polarity `on` (`condAt c on`, written `⟦c⟧?l` for
`on = false` and `⟦c⟧!l` for `on = true`) jumps to `l` when `c` evaluates to
`on`, reaches its own end when `c` evaluates to `!on`, and leaves the stack as
it found it; on an error of `c` it halts with the error. Its holes
(`Slot.jf`, `Slot.jt`) are filled with `l` once `l` is known (`fill`); the
length of the code does not depend on `l`.

A `&&` or `||` whose node `compileAt` would compile by its constructor (not
dead, not decided, not shared, with no shared node on its leftmost path, and
with no side `isTrue`; `splits`) is taken apart:

    ⟦a && b⟧?F = ⟦a⟧?F; ⟦b⟧?F
    ⟦a && b⟧!T = ⟦a⟧?End; ⟦b⟧!T; End:
    ⟦a || b⟧!T = ⟦a⟧!T; ⟦b⟧!T
    ⟦a || b⟧?F = ⟦a⟧!End; ⟦b⟧?F; End:

Any other condition is `⟦c⟧; jmpIfFalse F` (or `jmpIfTrue T`). The value code
of the connectives uses the jumping code of their first operand:

    ite c t e → ⟦c⟧?E; ⟦t⟧; jmp End; E: ⟦e⟧; End:
    and a b   → ⟦a⟧?F; ⟦b⟧; jmp End; F: pushBool false; End:
    or a b    → ⟦a⟧!T; ⟦b⟧; jmp End; T: pushBool true; End:

All jumps go forward. The other constructors compile their operands left to
right and then emit one instruction: `unaryApp op e` emits the instruction of
`op`, `binaryApp op a b` that of `op` (the deeper stack value is the left
operand), `getAttr`, `hasAttr` and `extHasAttr` one each, `set es` and
`record axs` `mkSet` and `mkRecord`, and an extension call the instruction of
its function (`extOpOf`). The constructors `decimal`, `datetime`, `duration`
and `ip` are folded at compile time from a literal string argument; a
non-literal or unparsable argument is a compile error, which a live node of a
typechecked expression never has (`typeOfCall`).

`raise e` (packed: `errhlt e`) is emitted for a node dead everywhere (§4.1). The
compiler does not fold the errors that literals decide (`9223372036854775807 + 1`): such an
expression compiles to the instructions that raise the error at run time.

### 4.3 Attribute hints

`getAttr a` carries an *attribute hint* (`AttrHint`), a guess of the position
of `a` in the record it reads: the index of `a` in the record type of the
operand in the first environment that types it, or, for an entity of type `t`,
the type `t`, which `resolveHints` replaces by the index of `a` in the
attributes of `t` once the program is assembled. No semantics reads the hint,
so nothing is proved about it. The Rust VM compares the field at the hinted
position first; a wrong hint costs one comparison.

### 4.4 Shared subexpressions

An expression such as `principal.age > 18 && principal.age < 65` computes
`principal.age` twice. The compiler computes such a node once when it is
evaluated before anything else in the node that contains it, which is the case
on the leftmost path.

<a id="def-leftpath"></a>
**Definition 10 (Leftmost path).** The *leftmost path* of `m` (`leftPath m`)
is the list of its first child, that child's first child, and so on. The first
child of `ite`, `and`, `or`, `unaryApp`, `binaryApp`, `getAttr`, `hasAttr`
and `extHasAttr` is the first operand; of a set, a record and a call, the
first element.

Evaluating `m` evaluates the nodes of its leftmost path first, the deepest
first. So an error of such a node is an error of `m`, and since `evaluate` is
a function, every other occurrence of the same expression in `m` has the
value of the first.

<a id="def-shared"></a>
**Definition 11 (Shared values).** The *shared values* (`SCtx`) are a list of
pairs `(e, k)` of an expression and a depth: the value of `e` is on the stack
at `k` cells below the top. Each operand pushed on top of them makes them one
cell deeper (`shift`). A node is *shared* when its expression is in the list
(`lookupS`); it then compiles to `dup k`.

<a id="def-candidate"></a>
**Definition 12 (Candidates).** The *candidates* of `m` under the shared
values `ctx` (`cands ctx m`) are the nodes `s` of the leftmost path of `m`
above the first node that is shared already, such that `s` is not a literal,
a variable or a connective (`&&`, `||`, `if`; `worth`), is not dead
everywhere, does not decide a boolean, and whose expression occurs at least
twice in `MTypedExpr.untyped m` (`occE`). They are listed deepest first.

A node `m` with candidates `s₁, …, sₙ` compiles to

    ⟦s₁⟧; …; ⟦sₙ⟧; ⟦m⟧'; nip; …; nip

where `⟦sᵢ⟧` is compiled with `s₁ … sᵢ₋₁` shared, `⟦m⟧'` with all of them
shared, and each `nip` drops one shared value from under the result
(`bindThen`). The connectives are excluded because counting their occurrences
compares long chains of `&&`. The candidates stop at the first node already
shared: below a shared node, the first occurrence of a candidate is not
compiled (the shared node is a `dup`), so sharing it would cost its code and a
`nip` and save nothing. The size bound (§12) relies on this. A value is
shared within one expression only, so no shared value lives across an error
handler.

`compileAt` is defined by well-founded recursion on the size of `m`. The
`set`, `record` and `call` cases map over the elements with their membership
proofs (Cedar's `List.mapM₁`).

## 5. Structured code

The two paths write a program as *structured code* (`IR.Code`,
`Exec/IR.lean`): code with conditionals, error handlers and sequencing, whose
leaves are Cedar expressions. The assembler (§9) lowers it to jumps. The
paths are proved against its semantics, without program counters.

<a id="def-code"></a>
**Definition 13 (Structured code).** The constructors of `IR.Code` are

    expr m | actionEq u | uidIn v us thn els | typeIs v T thn els
    | lit b | pick d | setRes k | setErr k | seq a b | cond thn els
    | guard m thn | handle body h | halt | skip

A run (`Code.exec req es inTry f`, `Semantics/IRSem.lean`) works on a *frame*
`f` of a stack of Cedar values, an array of result slots and the status of the
last caught error. `expr m` pushes the value of `m.untyped`, the expression `m` is a typing of (the
assembler compiles it from `m`); `actionEq u` pushes whether the
request's action is `u`; `uidIn v us thn els` runs `thn` if the UID of the
request variable `v` (the action, the principal or the resource) is in `us` and
`els` otherwise (it faults on the context); `typeIs v T thn els` runs `thn` if the
request variable `v` is an entity of type `T` and `els` otherwise; `lit b`
pushes `b`; `pick d` pushes a copy of the cell at depth `d` from the bottom;
`setRes k` pops a boolean into slot `k`; `setErr k` stores the last caught
status in slot `k`; `cond thn els` pops a boolean and runs one branch;
`guard m thn` evaluates `m.untyped` (compiled from `m`) and runs `thn` if it is `true`, as
`seq (expr m) (cond thn skip)` does, but the assembler's theorem asks the expressions of
`thn` to be correct only where `m.untyped` is `true`, and the assembler writes no `jmp` for the empty
else (the blocks of both paths use it, for the leading conjuncts of a policy that cannot raise an
error: `peel`, §7, §8);
`handle body h` runs `body`, and on a Cedar error drops what `body` pushed,
records the error's status and runs `h`; `halt` ends the run with the slots.
Handlers do not nest. A run ends with a frame, or exits with an error (with
the frame at that point), with `halt`, or with a fault (a wrong operand, a
slot out of range, a nested handler, or Cedar's `typeError`). `seqs` folds a
list with `seq`.

`uidIn action [u] thn els` and `seq (actionEq u) (cond thn els)` run the same
instructions. They differ in what the assembler's correctness theorem requires
of their expressions (§11.4): under `uidIn v us`, the expressions of `thn`
need to be compiled correctly only for the requests whose `v` is in `us`,
and those of `els` only for the others. `typeIs` is treated the same way, on
the type of `v`. This is what lets a path type the code of a branch over
the environments of that branch only.

Two combinators build dispatches from these constructors.

<a id="def-dispatchIn"></a>
**Definition 14 (Dispatch on actions).** For a list of pairs `(us, c)` of a
list of actions and a code, `dispatchIn [(us₁, c₁), …, (usₙ, cₙ)]` runs the
code `cᵢ` of the first `i` with the request's action in `usᵢ`; the last pair
has no test:

    dispatchIn [(us₁, c₁), …, (usₙ, cₙ)] = uidIn action us₁ c₁ (… (uidIn action usₙ₋₁ cₙ₋₁ cₙ))

`dispatchIn [] = halt`.

<a id="def-typeChain"></a>
**Definition 15 (Dispatch on a type).** For a request variable `v` and a list
of pairs `(T, c)` of an entity type and a code, `typeChain v [(T₁, c₁), …,
(Tₙ, cₙ)]` runs the code `cᵢ` of the first `i` with `v` of type `Tᵢ`; the last
pair has no test. A request of the `k`-th of `n` groups runs
`testCost k n = 3 · min(k + 1, n − 1)` instructions of tests before its code
(`loadVar`, `isType`, `jmpIfFalse` per test).

A third dispatch is on the UID of the principal or the resource, for the
policies pinned to a UID (§6.1): `uidChain v [(u₁, c₁), …, (uₙ, cₙ)]` is `uidIn v
[u₁] c₁ (… (uidIn v [uₙ] cₙ skip))`. It runs the code of the first `i` with the
request's `v` equal to `uᵢ`, and nothing if there is none
(`uidChain_exec_map`, `Thm/Pass/Pinned.lean`).

`Thm/Pass/Blocks.lean` proves once, for any list, that `dispatchIn` runs the
code of a pair that holds the request's action (`dispatchIn_exec`), and that
`typeChain` runs the code of a pair of the request variable's type
(`typeChain_exec`). The dispatch then chooses the pairs, and proves only that the
code of each pair is correct for the requests it receives.

The full path (§7) writes its three dispatches as a data type, the dispatch
tree (`Tree`, `Exec/Tree.lean`), and `lowerTree` gives its code:

    leaf envs items       -- the code of items, in order: seqs (items.map code)
    action classes        -- dispatchIn over the classes (us, tree)
    typeIs v cases        -- typeChain v over the cases (T, tree)
    uid v groups rest     -- seq (code of rest) (uidChain v over the groups (u, tree))
    seq a b               -- seq (code of a) (code of b)

A leaf holds the environments its items are compiled for and a list of items. The
code of an item is a parameter of the lowering, and the tree does not look inside
it: `codeIn us` under the class `us` of an `action` node, `code` elsewhere. It is
the block that `Exec/Structure.lean` makes of the item (§7). The code of a node is the combinator of the
codes of its children (`lowerTree_action`, `lowerTree_typeIs`, `lowerTree_uid`,
`lowerTree_seq`, `lowerTree_leaf`, `Thm/Pass/Tree.lean`), so the lemmas above are
the lemmas of the nodes, and the meaning of a tree is the `Code.exec` of its
lowering. A tree has one more node, `halt` (the code `halt`), which the decision path
(§8) puts at the end of each of its leaves, and it is a `Tree α` for items of any type
`α`: the full path's are `Pass.Item` and so are the decision path's. Both build their
trees with `indexTree` and `splitTree` (`Exec/Tree.lean`, §6, §6.1), whose parameters are
the leaf under the splits, what a group makes of an item, and the estimate of whether a
split pays.

## 6. Classes of actions and groups of types

Both paths split a program by the request's action and then by the types
of the principal and the resource, and build the code of each part over the environments
it serves. This section defines the two partitions and the order of their
parts.

<a id="def-partition-by-key"></a>
**Definition 16 (Partition by a key).** For a function `key : α → κ` and a
list `xs`, `groupByKey key xs` is the list of the classes of `xs` under equal
`key`: each class is the list of the elements of `xs` with one value of the
key, in the order of `xs`, and the classes are in the order of their first
element. `largestLast size l` is `l` with one element of the largest `size`
moved to the end, the others in their order.

The classes are disjoint, none is empty, and together they hold every element
of `xs` (`groupByKey_cover`, `groupByKey_sub`, `groupByKey_perm`). In a
dispatch the last part has no test, so `largestLast` puts the largest part
there: a request tests the parts before its own, and the order of the other
parts does not change the number of tests summed over all requests.

<a id="def-envsOf"></a>
**Definition 17 (Environments of actions).** The *actions* of `envs`
(`IR.envActions`) are the action UIDs of its
environments, each once. The *environments of* a list of actions `us`
(`IR.envsOf envs us`) are the environments of `envs` whose action is in
`us`.

A *class of actions* is a class of a partition of the actions of `envs` by a
key; each path has its own key (Definitions [22](#def-class-full) and
[31](#def-class-decision)). The code of a class needs to be correct only for
the requests of the environments of its actions (Definition
[14](#def-dispatchIn)).

<a id="def-groups"></a>
**Definition 18 (Groups of a type).** For a request variable `v` and a list of
environments `envs`, the *groups of `v`* (`groupsOf v envs`) are the pairs
`(T, envs_T)`, one per type `T` of `v` in some environment of `envs`, with
`envs_T` the environments of `envs` in which `v` has type `T`, the group of
the most environments last. The groups are disjoint, none is empty, and
together they hold `envs` (`groupsOf_cover`, `mem_groupsOf`, `groupsOf_sum`).

Both paths split the code of a class on the principal (`v = principal`) and
then on the resource (`IR.splitVars`), by a `typeChain` over the groups,
when a cost estimate says that the tests are paid for (Definitions
[26](#def-pays-full) and [33](#def-pays-decision)). The recursion is one function,
`splitTree base refine pays vs envs L` (`Exec/Tree.lean`): for each variable of `vs`
in turn, if there are two groups or more, it makes for each group the list of what
`refine` makes of each item of `L` there (`none` drops the item), asks `pays` whether
the split is worth the tests, and if so makes a `typeIs` node whose cases are the
trees of the groups, each over its environments and the items it kept; the leaf under
the last variable is `base envs L`. The full path's `refine` keeps an item the
group may run (`liveRefine`) and its `base` indexes the pinned items (`splitFull`); the
decision path's `refine` restricts the typing of the item to the group
(`refineItem`) and its `base` is the leaf of Definition [29](#def-branch).

### 6.1 Policies pinned to a UID

A policy whose principal scope is `principal == u` (`pinOf .principal p = some
u`; `resource == u` for the resource) is satisfied only by a request whose
principal is `u`. On any other request `p.toExpr` evaluates to `false`, with no
error: the principal scope is the first conjunct of `p.toExpr`, and the first
two conjuncts before the resource scope are booleans on a request of an
environment (`eval_pinned_false`, `Thm/Pass/Pinned.lean`). The dispatch can leave
the blocks of the policies pinned to a UID after the others, and run only the
blocks pinned to the request's UID.

`pinnedGroups key xs` groups the elements of `xs` that have a key by key, the
distinct keys in the order of their first element. A path indexes its
pinned blocks, on the principal and then on the resource (`pinVars`), when
`paysPinned` holds: there are at least 8, and a request of any UID skips at
least two of them (`8 ≤ n` and `4 ≤ 2 (n − |g|)` for every group `g`), where
the index costs a `jmpAct` and the `jmp` that ends the group. The program
that results is one `jmpAct` on the variable, with one entry per distinct
UID (`uidChain`, §9). The estimate counts instructions; the proof of each
path does not depend on it.

- *Full path.* `indexTree pol envs vs L` (`pol` is the policy of an item, so that
  the full and the decision path use the same function) is, for each variable of
  `vs` in turn, a `uid` node (§5): its `rest` is the tree of the items of `L` not pinned on
  it (indexed on the next variable), and its groups are the leaves of the
  pinned items, lowered to a `uidChain v` after the code of `rest`. The full
  program runs every block and the order of the blocks does not matter
  (`Inv`, §11.5), so the group of the request's UID runs after the others and
  the blocks of the other groups are skipped: their slots keep their `0`,
  which is their status (`stat_pinned`; `indexTree_run`, `Thm/Pass/Full.lean`).
  It is applied to the items of a class after its splits by type
  (`splitTree`), and to the policies scoped to every action (`fullTree`).
- *Decision path.* A leaf is the forbids, then the permits, then `halt`
  (`branchTree`). Each of the two phases is indexed (`indexTree`), and the permits stay
  after every forbid, since a satisfied permit ends the run. The block of a
  pinned item that a request skips is one whose item is not satisfied on that
  request: the item is satisfied exactly when its policy is, and a policy pinned to
  another UID is not (`over_faithful`, `phased_indexTree`, `branchTree_exec`,
  `Thm/Pass/DecisionTree.lean`, `Thm/Pass/Decision.lean`). The order of the blocks of
  a phase does not change the decision, and `sortByCost` puts the items of a branch with the
  shorter blocks first.

The chain does not apply to the policies of a template: the slot of a link is
not a literal of the compiled policy set (`DESIGN.md` §9.5).

## 7. The full path

The full path (`Exec/FullPath.lean`, `FullPath.codeOf envs mode ps`, with `envs =
schema.environments`) writes the program whose result slot `k` ends with the
status (Definition [5](#def-status)) of policy `k`. The response is computed
from the slots and the header (`responseOf`).

It is four steps. `fullTree envs mode items` builds a dispatch tree (`Tree`, §5)
of the items, with the functions of this section (`dispatchTree`, `classTree`,
`splitFull`, `indexTree`). `schedule` (`Exec/Schedule.lean`) orders the items of
each leaf; it is the identity for the full path, so the items of a leaf stay in
the order of the policies (`schedule_id`, `Thm/Pass/Tree.lean`). `lowerTree`
(`Exec/Tree.lean`) lowers the tree to code, with the blocks of
`Exec/Structure.lean`: `fullBlock` for the items outside a class and `classBlock`
under a class. `FullPath.codeOf` is that code, then `halt`. The tree and the dispatch
do not build a block or decide a handler; the blocks and the handler decision
(`needsHandler`) are in `Exec/Structure.lean` only. The cost model of the splits
(`liveFor`, `blockMin`, `paysFull`; Definitions [24](#def-scopeFF) to
[26](#def-pays-full)) is in `Exec/Cost.lean`, and works on the items of a leaf;
`blockMin` reads `needsHandler` and `safeAnns`, since the cost of a block depends on its
handler. The tree and the schedule have no theorem of their own: the theorems of
§11.5 are on the code of the tree.

<a id="def-item-full"></a>
**Definition 19 (Item and block).** An *item* (`Pass.Item`) is a triple
`(k, p, m)` of a position, a policy and the merged typing of `p.toExpr` over
`envs`. The *block* of an item (`fullBlock`, `Exec/Structure.lean`) is

    handledRes k m  =  handle (seq (expr m) (setRes k)) (setErr k)

which ends with the status of `p` in slot `k`, with the leading conjuncts that cannot raise an
error moved in front of the `handle` (Definition [19a](#def-peel)); without the `handle`, the block is
`seq (expr m) (setRes k)`. The block has the `handle` if
`needsHandler decided p` and the typing `m` is not safe (`safeAnns m`: every
annotation of `m` is dead or safe, Definition [4](#def-safe)). A policy whose expression is its
scope (no condition, and an action scope other than `action in [...]`;
`scopeOnly`) evaluates to a boolean and never raises an error, and so does a
policy whose typing is safe, on a request of an environment of the typing. The lemmas for
the decision are `needsHandler_bool` and `ItemSafe` (`Thm/Pass/Blocks.lean`: a structure with the two safety facts and `Valid` for the typing of the item and its restriction to a class; `itemSafe_of_merged`,
`Thm/Authorization/PolicyCorrect.lean`, proves `ItemSafe` from the typing), and `noHandler_bool`
puts them together: where the block has no handler, the policy evaluates to a boolean.
These are the places that change if the decision changes.

<a id="def-peel"></a>
**Definition 19a (Peeled block).** `peel tail m` (`Exec/Structure.lean`) is the code of the
expression `m.untyped` with the typing `m`, where `tail m` is the code of the part under the handler
(`handledRes k` in the full path, `handledStop allow` in the decision path):

    peel tail (ml && mr) =
        peel tail mr                         if isTrue ml        (decided `true`: not compiled)
        guard ml (peel tail mr)              if safeAnns ml
        tail (ml && mr)                      otherwise
    peel tail m = tail m                     for any other m

A block that needs a handler is `peel tail m` with `m` the typing of `p.toExpr`: the leading conjuncts of `p.toExpr`
(its principal scope, its action scope, its resource scope, and the left operand of the
first `&&` of its condition) that the typing decides `true` or finds safe (`safeAnns`: raise
none of the errors the typing allows) are tested outside the `handle`, in order, and the
`handle` covers the first conjunct that is not safe and everything after it. The code of the
rest runs only where the tests are `true` (`guard`, Definition [13](#def-code)), which is
why `LeavesOK` asks the expressions after a `guard` to be correct only there. Where a test is
`false` the policy is `false`, its status is `0` and the decision is unsatisfied, and nothing
else runs: the full block leaves slot `k`, which holds `0`. An error of the rest is caught
and its status stored as in Definition [19](#def-item-full), so the statuses are those of the
block without `peel`: the leading conjuncts cannot raise an error. Where the first conjunct is
not safe, `peel tail m = tail m`, so a policy with nothing to peel has the code of the block
of Definition [19](#def-item-full). A block with no handler (`safeAnns m`, or a scope-only policy) is not peeled.

The rule is on the typing of the policy, because the safety of a conjunct is read from its
annotation, which was computed with the capabilities of the conjuncts before it (§4.1). A leading
conjunct has none, so the condition on capabilities that moving a conjunct needs does not arise;
the rest is typed under the capabilities of the conjuncts that were moved, and
it is compiled inside the `guard`, where they hold. Conjuncts keep their order. A `&&` whose left
operand is itself a `&&` is one conjunct, a safe prefix, which is why the second stage of
`normMerged` (§3) nests the conjuncts after a safe prefix to the right.
How the rule meets the other rules: `normMerged` first nests the conjuncts that repeat a read to
the right (the sharing of §4.4) and the second stage then cuts after the safe prefix of that
form; `stops` (§8) is decided before `peel`, so a policy decided `true` is still only `stop`;
`safeTC` (an entity read under a `has` of the same expression is safe) is used for each
conjunct as it appears in `safeAnns`, so `principal has a && principal.a == 1` is one safe
prefix when it is the left operand of a `&&`, and a right-nested `has` is peeled alone and the
read after it goes under the handler; `sortByCost` and `blockMin` read the instructions or the
steps of the block, which are those of the peeled code (`blockMin`, an estimate, counts five
for a block with a handler, and a peeled block takes fewer on the requests where its test is
false); `mergeAction` and `Code.same` have a case for `guard`; `factor` and `hoistable` look at
the items, not at the blocks.

Slots start at `0`, so a policy that does not run has status `0`. The dispatch
uses this to skip the blocks of the policies whose status is `0` on every
request of a part of the program, which needs the action scope to be decided
at compile time.

Before it arranges the items, the full path removes the items that are
`falseEverywhere` (`Exec/FullPath.lean`): every root annotation
of the merged typing is `false` by a safe typing (`Compiler.annIs false`, the
test `foldB` uses, §4). Such a policy evaluates to `false` with no error on
every request of the schema, so its slot keeps its `0`; its header entry and
its slot stay, so the positions do not change. `falseEverywhere` implies
Cedar's `impossiblePolicy`, and the converse does not hold: `typeOfAnd` types
`a && false` as `false` without checking that `a` cannot fail, and
`permit(principal, action, resource) when { principal.age >= 18 && false }`
raises `entityDoesNotExist` on a request whose principal is not in the
entities, so `isAuthorized` lists it in `erroringPolicies`. An impossible
policy whose typing is not safe in some environment keeps its block.
<a id="def-scope-holds"></a>
**Definition 20 (Action scope holds).** The action scope of a policy *holds
for* the action `a` under the action schema `acts` (`actionHolds acts a`) when
`action == u` has `a = u`, `action is T` has `a` of type `T`, and `action in
u` (`action in [u₁, …]`) has `a` a descendant of `u` (of some `uᵢ`) in the
action hierarchy of `acts` (`ActionSchema.descendentOf`); `action` holds for
every action.

On a request of `env`, the action entity has the ancestors `env.acts` gives it
(`InstanceOfActionSchemaEntry`, part of `InstanceOfWellFormedEnvironment`), so
the action scope evaluates to whether it holds for the request's action
(`actionScope_eval`). A scope never raises an error, so when the action scope
does not hold, `p.toExpr` is `false` and the status of `p` is `0`.

<a id="def-live-action"></a>
**Definition 21 (Policy live for an action).** An item `it` is *live for* the
action `a` over `envs` (`mayHold envs a it`) when some environment of `envs`
has the action `a` and the action scope of `it` holds for `a` in it. The
*live items* of `a` are the positions of the items live for `a`.

All environments of a schema share `acts`, so over `schema.environments` an
item is live for an action of the schema exactly when its action scope holds
for that action. An item that is not live for the request's action has status
`0`.

<a id="def-class-full"></a>
**Definition 22 (Class of actions of the full path).** The *classes of
actions* of the full path (`actionClasses envs items`) are the classes of
the partition of the actions of `envs` by their live items (Definition
[16](#def-partition-by-key)), with the class of the most actions last. Two
actions are in one class exactly when the same items are live for them.

The *live items of a class* `us` (`liveIn envs us items`) are the items live
for some action of `us`; by Definition [22](#def-class-full) they are live for
every action of `us`.

**Modes.** In mode `plain` the tree is one leaf of all items (`fullTree`), and
the program is their blocks in order, then `halt`. In mode `dispatch` (the
default) the tree is

    seq (action [(us, classTree us) | us ∈ actionClasses envs items'])
        (indexTree pinVars [it | it ∈ items, anyAction it])

and the program is its lowering, then `halt`:

    seq (dispatchIn [(us, code of classTree us) | us ∈ actionClasses envs items'])
        (code of indexTree pinVars [it | it ∈ items, anyAction it]);
    halt

where `items'` are the items whose action scope is not `action` (`anyAction`):
a policy scoped to every action is live for every action, and is run once
after the dispatch instead of once per class. The tree of a class runs the
live items of the class only; the slots of the others keep their status `0`.
If `actionClasses` is empty, the dispatch is one leaf of `items'` (`dispatchTree`).

<a id="def-decides-scope"></a>
**Definition 23 (Class that decides a scope).** A class of actions `us`
*decides* the action scope of an item `it` when the scope holds for every
action of `us` (`mustHold`). The *typing of `it` in `us`* (`classTyping`) is the
merged typing `m` of the item with every annotation list filtered to the
environments of the actions of `us` (`Merged.restrict`). It is not typed again:
`restrict_merge` (`Thm/MergedTyping/Agree.lean`) says that the restriction of
`merge x ts` is `merge x` of the trees at the kept positions, and `atype env x ∅`
for one environment does not depend on the others.

In a class that decides the scope of `it`, the block of `it` has `p.toExpr` and
its typing in `us` (`classBlock`). The action scope is typed `true` in every
environment of `us`, and `compileAt` does not compile a conjunct that a safe
typing decides `true` (Definition [8](#def-decided)), so the scope costs no
instruction. The handler is decided by `needsHandler true p` and `safeAnns` of the class's typing.
`needsHandler true p` is on
`dropAction p`, the policy with the action scope `action`: where the scope holds,
`dropAction p` evaluates as `p` (`toExpr_dropAction`), and a policy with no
condition and no `action in [...]` scope is a boolean (`scopeOnly`). `safeAnns` is on the
typing restricted to the class (`classTyping`), which is safe more often than the typing over
all the environments. A policy
`permit (principal, action in [...], resource);` in a class that decides its
scope has no handler, since `dropAction p` is scope-only. Out of its scope a policy may not typecheck (`resource.editors` where the
resource may be of a type without `editors`), but `typePolicies` has required
that it typechecks in every environment of the schema, so the class has no
typing to compute. The template block (§1.4) restricts its typing over
`envsLive` in the same way.

The tree of a class (`classTree`: the live items of the class, on the environments of its actions) is then split by type.

<a id="def-scopeFF"></a>
**Definition 24 (Item live in a group).** An item `it = (k, p, m)` is *dead in
`env`* (`scopeFF env p`) when the principal scope or the resource scope of `p`
is typed `false` in `env` (Definition [3](#def-typed)). It is *live in* a
group of environments `envs_g` (`liveFor envs_g it`) when it is not dead in
every environment of `envs_g`.

On a request of an environment where `it` is dead, `p.toExpr` evaluates to
`false` without an error: the scopes come first in `p.toExpr` and never raise
an error. So the code of a group runs the items live in the group only, and
the slots of the others keep their status `0`. For instance, `principal is
Subscriber` is dead in every environment whose principal type is `FreeMember`.

<a id="def-blockMin"></a>
**Definition 25 (Least cost of a block).** The *least cost* of the block of an
item (`blockMin`) is the number of instructions it runs at least: `2`
(an expression of one instruction, and `setRes`) for a scope-only policy, and
`5` with a handler (`tryBeg`, `tryEnd`, `jmp` added).

<a id="def-pays-full"></a>
**Definition 26 (Split that pays, full path).** Splitting the items `L` of
a class into the groups `g₁, …, gₙ` *pays* (`paysFull L gs`) when, for each
`k`, the least costs of the items of `L` not live in `gₖ` sum to at least
`testCost k n` (Definition [15](#def-typeChain)).

The full program runs every block of its class, so a split that pays runs no
more instructions than the code it replaces, on every request of the class.
`splitFull vs envs L` (`splitTree`, §6) splits on the variables `vs` in turn: on `v`, if
`v` has at least two groups in `envs` and the split pays, it is a `typeIs v` node over
the groups, each group's tree being `splitFull` of the remaining variables on
the items of `L` live in the group (lowered to a `typeChain`); otherwise it
moves on to the next variable. With no variable left, it is `indexTree _ envs
pinVars L` (§6.1): a leaf of `L`, with the items of the policies pinned to a UID
in `uid` nodes, so that their blocks run only on the requests of that UID.

The decision whether to split is an estimate on instructions, not on time. It
counts tests and blocks; it does not count the cost of an expression beyond
its least cost.

## 8. The decision path

The decision path (`Exec/DecisionPath.lean`, `code envs ps`, with `envs =
schema.environments`) writes the program whose result slot `0` ends with `1`
for allow and `0` for deny. Only Cedar's decision is computed, so an erroring
policy counts as an unsatisfied one, and errors need no status. The decision path
uses this, and the typing over the environments of each part of the program,
to remove work.

It has the structure of the full path (§7). The items are those of the full
path, `(position, policy, typing)` (`Pass.Item`), with the typing of the policy
over all the environments (`mergedIn`). A dispatch tree (`Tree`, §5) selects the
items a request runs: an `action` node over the classes of actions, `typeIs` nodes
for the splits by type, `uid` nodes for the pinned items (`indexTree`,
`splitTree`, §6, §6.1), and `halt` at the end of each leaf, or, if the classes share forbids
(shared forbids, [below](#def-factored)), once at the end of the program. `lowerTree` lowers it with
the blocks of `Exec/Structure.lean`, and the order of the items of a leaf is that of
`Exec/Schedule.lean`. The typing of a policy is computed once. The typing over the
environments of a class, a group or an action is the typing over all of them with
the annotations of the other environments filtered out (`Merged.restrict`, §3), and the
analyses are read from the annotations.

<a id="def-conjuncts"></a>
**Definition 27 (Conjuncts).** The *conjuncts* of the typing of a policy
(`conjunctsM m`) are the typings of its principal, action and resource scopes and of
the conjuncts of its condition (`mflat`, which splits `&&`), in the order of
`Policy.toExpr`. A conjunct is *kept* over the environments of an item
(Definition [28](#def-ditem); `keptConj`) unless its typing is dead or `true` and safe in every environment of the
item. `p` is satisfied exactly when each of its conjuncts evaluates to `true`; a
conjunct that is not kept is `true` on every request of the item's environments, so
the cost estimate of a split counts only the kept ones (Definition
[32](#def-saving)).

<a id="def-ditem"></a>
**Definition 28 (Decision item).** The *item* of a policy `p` over the environments
`envs'` selected by a list of booleans `keep` (`restrictItem keep it`) is

- nothing, if `p.toExpr` is typed `false` in every environment of `envs'`
  (`dropped it`: every root annotation is typed `false`; the typing may raise
  errors, as an error counts as not satisfied): `p` is never satisfied on a request
  of `envs'` (`dropped_unsat`);
- otherwise the item with the typing of the item it restricts, restricted to `keep`.

The analyses of an item `it` over its environments read the annotations of its typing
`m` (`MTypedExpr`, §3), and do not type anything:

- `stops it`: every annotation of the root of `m` is dead, or typed `true` by a safe
  typing (`Compiler.annIs true`, Definition [8](#def-decided)). The policy is satisfied
  on every request of the environments (`item_ok`, from `bool_value`).
- `safeItem it`: every annotation of the root of `m` is dead or safe (`annSafe`: its
  `reads` field is `some []`, which is `safeTC []` of its typed expression, Definition [4](#def-safe)). The policy raises none
  of the errors the typing allows (`item_ok`, from `safeT_noErr_of_typeOf`).
- `allowOf it`: the policy is a permit.

The annotation of a node was computed with the capabilities that the conjuncts before
it give it, so `safeItem` is the judgment of the typing of the whole expression:
`context has a && context.a == 1`, with `a` optional, can be safe as a whole, and its second
conjunct typed alone does not typecheck. A conjunct typed
`true` by a safe typing is not rewritten away: `compileAt` compiles it to nothing
(Definition [8](#def-decided)). The item is satisfied exactly when its policy is, since
its expression is `p.toExpr`.

The item keeps the typing of `p.toExpr` restricted to the environments of its leaf
(`restrict`), and no typing is computed again in a class or a group
([`COMPILER_PASSES.md`](COMPILER_PASSES.md) §2.2).

<a id="def-branch"></a>
**Definition 29 (Branch).** The *block* of an item (`DecisionPath.block`) is
`stop allow` if `stops it`; if `safeItem it` holds, `seq (expr m) (cond (stop allow)
skip)`; otherwise `peel (handledStop allow) m` (Definition [19a](#def-peel)), with
`handledStop allow m = handle (seq (expr m) (cond (stop allow) skip)) skip`. `stop true` is `lit true;
setRes 0; halt`, and `stop false` is `halt`. The *leaf* of the tree for a list of items
(`branchTree`) is the forbids, then the permits, then `halt`: the lists are
`runForbids` and `runPermits` (`Exec/Schedule.lean`), and in each of them the items
after the first one that `stops` are not emitted (`cut`). Each of the two lists is
indexed on the principal and the resource (`indexTree`, §6.1).

A leaf halts with `0` at the first satisfied forbid, with `1` at the first satisfied
permit if no forbid is satisfied, and with `0` at its end, which is Cedar's decision
(`branchTree_exec`, `Thm/Pass/DecisionTree.lean`). The tree has a meaning of its own
without the early exit (`holds`, `Semantics/TreeSem.lean`): a leaf means whether some forbid
of its items is satisfied and whether some permit is, and the decision is no forbid and some
permit (`Decides`, §11.6). The `stop`, the `cut` and the order of the two lists matter only
to the code, and the proof that the code computes the meaning is `lowerTree_phase`
(`Thm/Pass/Order.lean`) and `branchTree_exec`.

Two actions can share a branch when the items of each are those of the same
policies, with typings of the same profile. The dispatch compares the items.

<a id="def-signature"></a>
**Definition 30 (Profile and class key).** The *profile* of a merged typing
(`profile`) is the list, over its nodes, of whether the node is dead everywhere,
whether every annotation is `none` or typed `true` by a safe typing, and whether every
annotation is `none` or typed `false` by a safe typing. The *class key* of an action `a`
(`classKey`) is, for each item of the policies over the environments of `a` (the items
that are not dropped), its position, `safeItem`, and the profile of its typing.

The position fixes the policy, so the expression. The profile is what `compileAt` reads
of a typing besides the expression and the attribute hints: dead nodes and decided
booleans (§4.1). `safeItem` is what the handler depends on. Two typings of one
expression with the same profile, over two sets of environments, merge into a typing
over both with the same profile, and the same `safeItem`:
`profile_restrict_union` and `safeItem_restrict_union` (`Thm/Pass/Merge.lean`). So the
item over the environments of both actions has the code of the item of either, up to the
attribute hints. That the code `compileAt` gives depends on the typing only through its
profile, its safety and the hints is not proved; the compiled policy sets of the cases and
`Tests/DecisionClasses.lean` check it on examples.

The key holds the positions. A key made of the effect, the expression and `safe` of each
item, after the conjuncts of each policy are dropped, would give the same key to two
policies whose conjuncts all drop. A class of actions whose policies differ would then
be compiled over the union of their environments, where no action scope is decided, and
its block would test `action in [...]` at run time. `Tests/DecisionClasses.lean` fails when
the position is dropped from the key.

<a id="def-class-decision"></a>
**Definition 31 (Class of actions of the decision path).** The *classes of
actions* of the decision path are the classes of the partition of the actions of
`envs` by their class key (Definition [16](#def-partition-by-key)), with the class of the
most actions last.

The items of a class of one action are those of that action. The items of a larger
class are the items of the whole set restricted to the environments of all its actions
(`classItems`), so they are correct for each of them (`over_restrict`). The tree of a
class is split by type, like the code of a class of the full path, except that the
items of each group are restricted to the group's environments (`refineItem`): the
policies typed `false` in the group are dropped, and the conjuncts that the group's typing
decides are folded. A request can leave a branch after any policy it runs (the first
satisfied forbid or permit), so the estimate compares savings and tests at every such
point.

With 129 actions and one policy `action in [29 actions]`, the 29 actions form one
class and the other 100 the last one, so a request makes at most 29 tests instead
of 128. In `hotel_chains`, `resource is Property` is typed `true`
for `viewProperty` and `false` for `viewHotel`, so over both it decides nothing, and a
class of the two would keep the test: the profiles differ and the actions are in two
classes.

<a id="def-saving"></a>
**Definition 32 (Saving).** The *saving* of a policy in a group (`saving o s`), for
its item `o` in the branch the group replaces and its item `s` in the group, is `3`
when the group drops a policy the branch runs; when both run it, it is three times the
number of conjuncts that `o` keeps before the first one that `s` keeps (`saved`, from
`keptConj`; all of those of `o` if `s` keeps none). Three instructions are the cost of
a scope test (`loadVar`, `isType`, a jump). Conjuncts dropped after the first kept one
may not run on every request, and are not counted.

<a id="def-pays-decision"></a>
**Definition 33 (Split that pays, decision path).** Splitting the branch of the
items `L` into the groups `g₁, …, gₙ`, with the items `Lₖ` in `gₖ`, *pays* (`pays`) when
for each `k` and each point at which a request can leave the branch (after each policy
the branch runs, in the order of the branch, `execOrder`, and at its end), the savings of
the policies up to that point sum to at least `testCost k n` (`covers`). It is not the
estimate of the full path (`paysFull`, Definition [26](#def-pays-full)): that one
sums the blocks the group skips, because the full program runs every block of its
class, and this one asks for the coverage at each exit point, because a request can
leave the branch early. They count different things, so they stay two functions.

The decision program is

    dispatchIn [(us, splitBranch splitVars (envsOf envs us) (items restricted to envsOf envs us))
                | us ∈ classes of actions]

A schema with one action, or whose actions all have the same class key, has no test on
the action.

<a id="def-merge-code"></a>
**Classes with equal code.** The code of the tree is then rewritten by `mergeAction`
(`Exec/Simplify.lean`, [`COMPILER_PASSES.md`](COMPILER_PASSES.md) §2.5, §2.7). In a chain of `uidIn .action`
(what `dispatchIn` makes, also inside the `seq` of `factoredTree`) whose classes have no UID in
common (`pairwiseDisj`, tested on the code), the classes whose code is that of the last class,
which runs when no test holds, are dropped, and the other classes with equal code are one class
with the UIDs of all of them. Code is equal when it is structurally equal without expression
leaves (`Code.same`). The assembler writes one `jmpAct` entry per UID and one body
per class, so a merged class has one body. Classes that have the same instructions from different
expressions (`hotel_chains`) are not merged. The rewrite is exact: `mergeAction c` runs as `c` for
every request, frame and handler state (`mergeAction_exec`), and `LeavesOK`, `LeavesCompile` and
`bound` pass through it (`Thm/Pass/Simplify.lean`; the lemma that carries it is `pick_merge`: the
merged chain picks the code of the class that held the action). It is a rewrite of the code and
not of the tree because the meaning of the merged class as a tree is not the decision over the
environments of both actions.

<a id="def-factored"></a>
**Shared forbids.** A policy that is a forbid, is typed other than `false`
in every environment, and is not always satisfied (`hoistable`), and whose item is in every
branch of every class with the same safety and typing profile as over all the environments
(`codeKey`; `sharedPositions`), is *shared*. With at least two classes and some shared
policy, the tree is `factoredTree`:

    seq (forbids of the shared items, indexed)
        (seq (action [(us, splitFall S ...) | us ∈ classes]) (seq (permits of the shared items, none) halt))

The branches of the classes do not have the items of the shared policies (`splitFall` is
`splitBranch` without them), and end with the forbids and the permits of the class, with no
`halt`: a request falls through to the end of the program, which is the `halt`. The forbids
of the shared items run before the dispatch, and all the forbids run before any permit
(a class's forbids precede its permits, and the permits of the shared items, if there were
any, would follow the dispatch). The shared item is the item of `all`, over all the
environments, and is compiled once; the class that had it had the same code up to the attribute
hints, by the choice of `codeKey`. With no shared policy the tree is the one of Definition
[33](#def-pays-decision).

Forbids are shared, and a permit is shared only if it comes after the other permits of every
leaf by position (`hoistableLast`). The tree and its proof allow any positions, permits
included (`factoredTree_ok`), but a permit that runs after the permits of the class loses the
early exit of the requests it allows: the instructions saved are spent on the requests that the
class's own permits would have allowed first. The shared forbids run on every request that no
forbid before them satisfies, wherever they are. A permit that already comes last runs where it
does without sharing, so sharing it only removes copies; among the benchmark cases only
`cbm/oopsla/github` has one.

## 9. The assembler

`asm lits base c` (`Exec/Assemble.lean`) lowers the structured code `c` to
`Instr`, with its first instruction at `base`, and extends the literal table:

    cond t e          → jmpIfFalse E; t; jmp End; E: e; End:
    handle b h        → tryBeg H; b; tryEnd; jmp End; H: h; End:
    actionEq u        → loadVar action; pushUid r; eq
    typeIs v T t e    → loadVar v; isType T; jmpIfFalse E; t; jmp End; E: e; End:
    uidIn v us t e    → jmpAct v tbl d; T: t; jmp End; E: e; End:
    expr m            → compileExpr m (§4)

`seq` concatenates, `skip` emits nothing, and `lit`, `pick`, `setRes`,
`setErr` and `halt` are one instruction each. In `uidIn v us t e`, the table
`tbl` maps each UID of `us` to `T`. Its `els` branch `e` is assembled with
no head of its own (`asmX`) if `e` is itself a `uidIn` on the same variable
`v`, as in a dispatch (Definition [14](#def-dispatchIn)) or in a `uidChain`:
its table joins `tbl`, its default is `d`, and its body follows. Otherwise `e`
keeps its head, if it has one, and `d := E`. A dispatch on `n` classes is then
one `jmpAct`, with one entry per action of the first `n − 1` classes, and the
`n` bodies; a chain of `n` groups is one `jmpAct` on the principal (or the
resource), with one entry per UID. Each table has every UID once (`firstEntries`) and is sorted in
the key order of the store's index (`canonTbl`, `keyView`), which the Rust
decoder checks. All jumps go forward. `assemble nres c` returns a
`CompiledProg` with the instructions, the literal table and `nres` result
slots.

## 10. The compiled schema

The VMs do not check that a request and its entities conform to the
schema; the theorems assume it ([`DESIGN.md` Definition 9](DESIGN.md#def-conform),
Definition [1](#def-env)). `compileSchema
schema` (`Exec/SchemaCheck.lean`) compiles the schema to tables that the
checked path of the Rust runtime ([`DESIGN.md` Definition 12](DESIGN.md#def-checked)) uses to check it: a table of type nodes, children before parents, with
equal types sharing one node, and per entity type and per action the entries
that refer to the nodes. `encodeSchema` writes them (`"CESC"`, version 1, with the schema id, the
SHA-256 hash of the tables, in the header) for the Rust kernel. The checks that run on the tables (`checkRequest`,
`checkEntities`) are in `CedarxSpec/Exec/SchemaTables.lean`, with the tables,
since the runtimes read them; [`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §6.5
describes the kernel's checker and [`DESIGN.md`](DESIGN.md)
§4.1 the design. `checkRequest_iff` and `checkEntities_iff`
(`Thm/SchemaCheck.lean`) prove that the checks accept exactly what Cedar's `validateRequest`
and `entitiesMatchEnvironment` accept, for a request whose context is canonical
(`Canonical (.record req.context)`) and for entities whose attributes and tags are canonical,
in an environment of the schema. The theorems about the Rust checks are in `DESIGN.md` §3.1 and §4.

## 11. Correctness

Each part of the compiler is proved against the semantics of its output:
the merged typing against `typeOf`, the expression compiler against the
instruction semantics `InstrSem`, the paths against Cedar through
`Code.exec`, and the assembler against the program machine `ProgSem`
(`InstrSem` and `ProgSem` are described in
[`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §3). The top-level theorems that
compose them are in [`DESIGN.md`](DESIGN.md) §3. Where a theorem is about a request, the request
and the entities conform to an environment of the schema
([`DESIGN.md` Definition 9](DESIGN.md#def-conform)), and where it needs it they are also canonical
([`DESIGN.md` Definition 10](DESIGN.md#def-canonical), `InputsCanonical`). The checked end-to-end
theorems of cedarx prove canonicity ([`DESIGN.md`](DESIGN.md) §3.4).

### 11.1 The merged typing

`atype_agrees` (`Thm/MergedTyping/Agree.lean`): the root of the typing tree is
what `typeOf` returns,
`(atype env x c).ann = some (typeOf (substituteAction env.reqty.action x) c env)`.
The `&&`, `||` and `if` cases use that the combinators do not read the result
of a child that `atype` marked dead. `mergedIn_typechecks`: when
`mergedIn p envs` succeeds, `p` typechecks in every environment of `envs`. `mergedIn_typed`
(`Thm/Authorization/NormalizeTyped.lean`): the typing `normMerged` rewrites along with a policy
is `mergedIn` of the rewritten policy (§3).

The compiler runs `atypeAll` and keeps slim annotations; the theorems above are stated with
`atype`, `merge` and `checkTyping`. These connect the two (`Thm/MergedTyping/All.lean`,
`Slim.lean`, `Agree.lean`):

- `atypeAll_merge`: if every live entry of `sts` holds its environment's `subst env x`,
  then `atypeAll x sts = (merge x (sts.map (tr x)), sts.map fun s => (tr x s).ann)`, with
  `tr x s` the dead tree or `atype env x c`; by the mutual recursion of `atypeAll`, with a
  lemma per constructor and environment. `atypeAll_root` is the root call. From it,
  `mergedIn_eq` states that `mergedIn` is `atype` in each environment, `checkTyping` on each
  tree, and `merge` of the trees, which is the specification of the typing pass; `rootTypes_eq`
  gives the roots as `(atype env p.toExpr ∅).res`, and `typeIn_eq` gives `typeIn` as
  `typeOf` on the substituted expression.
- `atypeC_eq`, `mergedInC_eq` (`Thm/MergedTyping/Classes.lean`): the walk by classes (`atypeC`) is
  `atypeAll` expanded to all environments, and `mergedInC canon p schema` is `mergedIn p
  schema.environments`, from `atype_congr` and `groupFirstFit_agree`; `typePolicies_eq_ref` states that
  `typePolicies` is the check of §1.3 with `mergedIn` over `schema.environments` for each policy.
- `safeTC_reads`: `safeTC caps t = (readsT t).any (·.all caps.contains)`.
- `slimRes_typeOfAnd`, `slimRes_not`: `andSlim` and `notSlim` commute with `slimRes`;
  `slimAnn_andAnnR` and `slimAnn_notAnnR` (`NormalizeTyped.lean`) lift them to `Normalize`'s
  `andAnn` and `notAnn`.
- `annIs_slimAnn`, `annSafe_slimAnn`, `annFF_slimAnn`, `findSome_annTy`: each consumer of an
  annotation gives on the slim form the answer it gave on the full `ResultType`
  (`annIsR`, `annSafeR`, `annFFR`, `annTyR`, the definitions on the full `ResultType`, kept as specification).
- `merged_root_anns` (`Thm/MergedTyping.lean`) states that the root annotations of
  `merge p.toExpr (policyTypings p schema)` are
  `slimAnn (some (typeOf (substituteAction env.reqty.action p.toExpr) ∅ env))`.

`Tests/AtypeAll.lean` (20 tests) compares `atypeAll` with `merge` of `atype`, and its root
results with `typeOf`, on example policies and expressions.

### 11.2 Compilation succeeds

`compileAt` fails only on an extension constructor whose argument is not a
literal string that parses, and does not look at nodes dead everywhere
(`Thm/Compilation/`).

| theorem | statement |
|---|---|
| `compileAtL_total` | the merged typing compiles if each annotation of each node is dead or a successful `typeOf` (`Good`) |
| `compile_total` | `x` typechecks in every `env ∈ envs` → `compile (merge x (envs.map (atype · x ∅)))` succeeds |
| `mergedIn_ok_of_typechecks` | `typecheckPolicy p env` succeeds for every `env ∈ envs` → `mergedIn p envs` succeeds |
| `typePolicies_ok_of_accepted` | `schema.validateWellFormed = .ok ()` → `NonVacuous schema` → `validatePolicies ps schema = .ok ()` → `typePolicies ps schema` succeeds (`validatePolicy_ok_iff_typechecks`: `validatePolicy` accepts iff `checkEntities` does and `typecheckPolicy` succeeds in every environment) |
| `typePolicies_accepted` | `typePolicies ps schema = .ok ms` → `schema.validateWellFormed = .ok () ∧ validatePolicies ps schema = .ok ()` |
| `decisionProg_total`, `fullProg_total` | `ms` are the typings `typePolicies` returned → `decisionProg ps ms schema`, `fullProg ps ms schema mode` succeed |
| `compilePolicySet_ok_of_validate` | `schema.validateWellFormed = .ok ()` → `NonVacuous schema` → `validate ps schema = .ok ()` → `compilePolicySet ps schema kind mode` succeeds |
| `validated_compiles` | `schema.validateWellFormed = .ok ()` → `NonVacuous schema` → `validate ps schema = .ok ()` → `∃ cps, compilePolicySet ps schema kind mode = .ok cps` (`compilePolicySet_ok_of_validate`) |
| `DecisionPath.codeOf_ok` | `mergedIn p envs = .ok m` for each policy and its typing → `DecisionPath.codeOf envs (ps.zip ms)` computes Cedar's decision on the requests of `envs` and its expressions compile |
| `validated_compiles_decision` | `schema.validateWellFormed = .ok ()` → `NonVacuous schema` → `validate ps schema = .ok ()` → `compileDecision ps schema` succeeds |
| `accepted_compiles` | `schema.validateWellFormed = .ok ()` → `NonVacuous schema` → `validatePolicies ps schema = .ok ()` → `compilePolicySet ps schema kind mode` succeeds |
| `accepted_compiles_decision` | the same hypotheses → `compileDecision ps schema` succeeds |
| `compiles_accepted` | `compilePolicySet ps schema kind mode = .ok cps` → `schema.validateWellFormed = .ok () ∧ validatePolicies ps schema = .ok ()` |
| `compileDecision_accepted` | `compileDecision ps schema = .ok p` → the same conclusion |
| `validatePolicy_iff` | `validatePolicy p schema = .ok ()` ↔ `validate [p] schema = .ok ()` ∨ `validate [p] schema = .error (.impossiblePolicy p.id)` |

`NonVacuous schema` (`Cedarc.Schema.NonVacuous`, `Exec/SchemaCheck.lean`) states that the schema has
at least one request environment; `typePolicies` rejects a schema with none
(`typePolicies_nonVacuous`), so the completeness theorems take it as a hypothesis.
`validated_compiles` and `validated_compiles_decision` follow from the `accepted` ones, since
`validate` accepting implies `validatePolicies` accepting (`validatePolicies_of_validate`).
`compile_total`, the `validated_compiles*` theorems and the last five rows are stated in
`Thm/Compilation.lean`, and `validatePolicy` and `validatePolicies` are defined in
`Thm/Compilation/Spec.lean`. The proofs go through `typePolicies_ok_of_accepted` and
`typePolicies_accepted` (`Thm/Compilation/Validated.lean`).

These theorems are about `compilePolicySet`, `compileDecision` and `compileSetT`, which return a
`PCompiledPolicySet` or a `PProg`. The functions that encode them to bytes (`compilePolicySetEncoded`,
`compilePolicySetEncodedT`, `compilePolicySetEncodedH`) can still return an error, on the limits of
[`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §4.5, and no theorem says that they succeed.

`Good` passes from a node to the children `atype` keeps; a constructor node
live in some environment has a successful `typeOfCall`, which accepts only a
literal string that parses. `asm_total`: the assembler fails only where an
expression does not compile.

### 11.3 Expressions

<a id="def-simk"></a>
**Definition 34 (Simulation of an expression).** The code `code` of `x`
placed at `base` *simulates* `x` on a request (`SimK`) when, run in `InstrSem`
from any stack `S` that holds the shared values at their depths (`CtxOK`), it
reaches `base + code.length` with `erase v :: S` in at most `code.length`
steps if `evaluate x` returns `v`, and halts with `e` if `evaluate x` raises
`e ≠ typeError`. `erase v` is `v` with every set rebuilt by `Set.make`.

`compileAt_sim` (`Thm/Compiler/CompileCorrect.lean`) proves that the code of a
merged typing simulates its expression on every request of an environment
whose typing tree is in the merge and in which the expression typechecks. The
proof follows Nipkow and Klein's stack-machine compiler proof. The induction
is on `x`, and carries the environment's typing tree of the node, its
capabilities `c` and `CapabilitiesInvariant c`. At each node, `typeOf` on the
substituted node succeeds; Cedar's `type_of_preserves_evaluation_results`,
`substitute_action_preserves_evaluation` and
`typechecked_is_well_typed_after_lifting` give the well-typed `TypedExpr` the
erasure lemmas need, and `type_of_is_sound` gives that an operand typed
`false` (`true`) evaluates to `false` (`true`) or to an error, so a child dead
in the environment, possibly a `raise`, is never reached. `typeError` is
excluded because the typing rules it out; this is what lets `true && b` be
the code of `b`.

The erasure algebra is in `Thm/Compiler/EraseOps.lean` (erasure commutes with
`Set.make`, `Map.make`, `getAttr`, `hasAttr`, `hasAttrs`) and
`Thm/Compiler/EraseTyped.lean` (`erase` is injective on canonical values of
one type, `erase_inj`, which `eq` and the set operators need; `apply₁_erase`,
`apply₂_erase`, `call_erase_*`). With shared subexpressions the induction is
mutual with the node itself (`node_sim`): a shared node is a copy (`sim_dup`);
otherwise the candidates run first and `nip` drops them (`bind_sim`). Each
candidate is the merge of a subexpression typed in the same environment and
capabilities as the node, whose error is the node's (`leftPath_merge`,
`FirstOf`), so the induction applies to it. The proofs use only that the
candidates are on the leftmost path (`candsL_sub`), so the choice of
candidates can change without them.

### 11.4 The assembler

<a id="def-leavesok"></a>
**Definition 35 (Leaves compiled correctly).** An expression leaf `expr m`
is *compiled correctly* for a request (`LeafOK`) when the code of `m`, at any
base, simulates `m.untyped` (Definition [34](#def-simk)). A structured code has its
*leaves compiled correctly* for a request (`LeavesOK`) when every leaf is,
except that under `uidIn v us thn els` (`typeIs v T thn els`) only the leaves
of the branch the request takes need to be.

`asm_correct`, `assemble_correct` (`Thm/Program/Assemble.lean`): for a code
whose leaves are compiled correctly for the request, the program machine runs
the assembled instructions as `Code.exec` says, within as many steps as there
are instructions. `exec1_frame` lifts an expression step to a program step on
a framed stack, and `lift_next`, `lift_err` and `lift_ok` lift whole expression
runs. The head of a `uidIn` is one `jmpAct`, and its `els` branch has no
head if it is a `uidIn` on the same variable, so `asmX_correct` is stated on
the body that `asmX` writes, with its table and default, for the UID `ua` the
head dispatches on (`XPost`): the target the table gives (`actTarget`) is in
the body, and from it the machine runs as `Code.exec` says, to the end of the
body. `asm_of_X` puts the head in front (`actTarget_canonTbl`); on a request
variable that holds no UID (the context) `Code.exec` faults and nothing is
claimed.

### 11.5 The full path

`FullPath.codeOf_exec` (`Thm/Pass/Full.lean`): in every mode, on a request and entities that
conform to an environment of `envs` (`InstanceOfWellFormedEnvironment`), if every policy evaluates
to a boolean or to an error other than `typeError` (`ItemOK`), the full code halts with the statuses of
the policies. The proof tracks which slots hold their final status (`Inv`), so
the order of the blocks does not matter. In mode `dispatch`, `dispatch_full`
runs the class of the request's action (`dispatchIn_exec`, `groupByKey_cover`,
`largestLast_perm`) and adds the slots of the items not live for it with
status `0` (`stat_not_mayHold`, from `actionScope_eval`). `StoresTarget`: a block sets its slot `k` to its target, for every frame whose slot holds `0` or
the target; the blocks run in any order and `Inv` gives that precondition for a slot that is
`0` or already final. The precondition is for a block that is peeled (Definition [19a](#def-peel)): where a leading
conjunct is `false` the block leaves the slot, whose target is then `0` (`block_exec`, `set_zero`).
`classBlock_stores`:
the block of an item in a class that decides its scope stores the status of
`p.toExpr`; the expression is the same, and the handler is left out only where
`needsHandler true p` is false, that is where `dropAction p` is scope-only, which
evaluates as `p` where the scope holds (`needsHandler_bool`, `toExpr_dropAction`), or where the
typing of the class is safe (`ItemSafe`, `noHandler_bool`). The typing of the class is valid for the request because
it is the merged typing over the environments of the class, which hold the
request's environment (`classValid`, from `restrict_merge_filter`; `Valid.leafOK`, from `compileAt_sim`). A class split by type (`splitTree_run`, on `splitFull`)
runs the blocks of the request's group and adds the items not live in it with
status `0` (`stat_scopeFF`). The leaves need to be compiled correctly only in
the class of the request's action (`leaves_arrange`, `dispatchIn_leaves`).
A group of pinned items is run only for the request's UID, and the slots of
the others are added with status `0` (`indexTree_run`, `stat_pinned`, §6.1).
The items removed as `falseEverywhere` (§7) are added without running by
`inv_skips`, from the hypothesis `hdrop` of `FullPath.codeOf_exec` (their status is
`0`), which the callers prove with `Proof.items_false` from the merged typing
(`Thm/Authorization/PolicyCorrect.lean`, `DecisionPath.bool_value`).
#### The peeled blocks

`Thm/Pass/Peel.lean`. `Valid req es x m` says that `m` is the typing of `x` over trees, one of which
is the tree of an environment `env` of the request, under capabilities that hold on it
(`ts[k]? = some (atype env x c)`, `typeOf x c env` succeeds, `CapabilitiesInvariant c`). It is what
`compileAt_sim` needs, and `Valid.leafOK` is `LeafOK` from it. For `x = xl && xr`, `Valid.and_left`
gives it for the left operand, and `Valid.and_right` for the right one if the left one evaluates
to `true` (`atype_and`, `typed_bool`: where it is `true` it is not typed `false`, so the tree of
the right operand is not dead; and it is typed under the capabilities the left one gives, which hold
by `typed_facts`). `Valid.safe_bool`: a left operand with `safeAnns` evaluates to a boolean
(`safeTC_noErr_of_typeOf`, and its type is a boolean by `typeOfAnd`), and `Valid.isTrue_eval`: an operand `isTrue` evaluates to `true`
(`foldB_eval`). From these:

- `peel_leaves`: `LeavesOK` of `peel tail m` for every valid `x m`, if `tail` has it for the valid
  pairs it is applied to (the leaf after a `guard` is correct where the test is `true`);
- `peel_compiles`: `LeavesCompile`, from `Compilable x m` (`m` is a typing whose trees are each dead
  or successful, `compileAtL_total`);
- `peel_exec`: the run of `peel tail m` is the run of `tail m`, or `x` evaluates to `false` and
  the run leaves the frame as it was. The hypothesis on `tail` is that it runs the same on `r` as on
  `l && r` where `l` is `true` (the run of an `expr` depends on the value only: `eval_and_of_true`);
- `peel_bound`: the code has at most `5 * mnodes m + C` instructions if `tail` has: a `guard`
  takes the instructions of its test and one, and drops the five of the `&&` node.

`block_exec` (full) and `DecisionPath.block_exec` use `peel_exec`: the first case is the proof of the
block with a handler, as in Definition [19](#def-item-full), and the second is a block that leaves the frame, whose slot
holds `0` (full) or whose item is unsatisfied (decision).

### 11.6 The decision path

The facts come from Cedar's `type_of_is_sound`, with no capabilities, on a
request of an environment of the branch (`Thm/Pass/Decision.lean`):

- `ff_unsat`: an expression typed `false` is not satisfied (`dropped_unsat` for an
  item);
- `bool_value`: an expression typed `true` (or `false`) by a safe typing evaluates to
  `true` (`false`) (`item_ok`, for `stops`);
- `bool_facts`: an expression typed as a boolean evaluates to a boolean or to
  a `Bad` error (`Bad` is `entityDoesNotExist`, `extensionError` or
  `arithBoundsError`);
- `safeT_noErr_of_typeOf`: a safe typing raises no `Bad` error (`item_ok`, for
  `safeItem`).

The theorems on trees do not depend on the items (`Thm/Pass/DecisionTree.lean`). An item
is described by `Ops`: its policy, its effect, whether it is always satisfied, its block,
and when a request satisfies it; `Sane O envs L` says that, on the requests of `envs`, the
blocks of the items `L` end the run with the item's decision if it is satisfied and otherwise
leave the stack and the slots (`BlockSpec`), a pinned item is satisfied only on its UID
(`PinOK`), an always-satisfied item is satisfied, and the expressions are compiled correctly
and compile; `Faithful O ps envs L` adds that some item of `L` of an effect is satisfied
exactly when some policy of `ps` of that effect is.

The proof has two parts, and the early exit is only in the second. *The meaning of the tree*
(`holds`, `Semantics/TreeSem.lean`) has no early exit: a leaf means that some of its items
is satisfied, the nodes select a child by the request, and `seq` and the rest of a `uid`
node are an OR. `Decides O ps envs t` says that its pair (some forbid, some permit) is
Cedar's, so that the decision is no forbid and some permit (`allow_iff`). `holds_indexTree`
shows that the index on UIDs keeps the meaning, `cut_sat` that the `cut` does, and
`holds_branch_forbid` and `holds_branch_permit` that the leaf `branchTree` means whether
some forbid and whether some permit of its items is satisfied; `branchTree_decides`,
`typeIs_decides` and `action_decides` give `Decides` for a leaf, a split on types and a
dispatch on classes of actions. *The code* has the early exit: `lowerTree_phase`
(`Thm/Pass/Order.lean`) shows that the code of a phase, a tree of leaves and `uid` and `seq`
nodes over items of one effect, ends the run exactly when the tree holds, and
`branchTree_exec` that the leaf halts with `1` exactly when no forbid and some permit holds.
`branchTree_ok` shows that a leaf of faithful items is `Sound`: `Decides`, and `BranchOK envs
ps c` for its code (it halts with Cedar's decision; its expressions are compiled correctly;
it compiles). `splitTree_ok` shows that a split by type is sound if what a group makes of the
items is again such items, and `dispatch_ok_tree` that the dispatch on classes of actions
is, if every action of `envs` is in a class and each class is sound over the environments of
its actions.

For the tree with shared forbids ([§8](#def-factored), `Thm/Pass/Factor.lean`)
the meaning of a class is Cedar's pair together with a context, the shared items
(`MeansWith`), and its code falls through (`FallsOK`, `Out2`): it halts with `deny` if its
forbids are satisfied, with `allow` if not and its permits are, and otherwise returns the
stack and the slots it was given. `branchFall_ok` gives that for a leaf of sane items,
`splitTree_gen` and `typeIs_fsound`, `action_fsound` pass it up the tree, and `factored_ok`
shows that the shared forbids, then the dispatch, then the shared permits, then `halt`, halt
with Cedar's decision. It holds for any list of shared items whose items are sane, and
`factoredTree_ok` (`Thm/Pass/Decision.lean`) for any list of positions of `all`: the
class's items at those positions are removed, and each has a copy at the same position
and policy among the shared items (`PosOK`, `leaf_context`).

The items of the decision path are those of `Thm/Pass/Decision.lean`. `Over ps envs
L` says that every policy is typed as a boolean in every environment of `envs`, that `L` has
for each policy of `ps` an item with the policy's typing over `envs`, or that no request of
`envs` satisfies the policy (`Unsat`); `over_faithful` shows such items are faithful
(`block_exec`, `leaves_block`, `valid_typed`, `PinOK`), and `over_restrict` that restricting
them to the environments a predicate selects gives such items over those (`restrict_merge_filter`,
`dropped_unsat`). `over_index` shows that the items `codeOf` makes from `mergedIn` are over
`envs`, `decisionTree_ok` that its tree is sound (`classList_items`, `splitBranch_ok`,
`factoredTree_ok`), `decisionTree_decides` that its meaning is Cedar's decision, and
`DecisionPath.codeOf_exec` states that the code, after `mergeAction` (`codeOf_ok`: `BranchOK` of the code of the tree passes through the rewrite), halts with `1` exactly when `isAuthorized` allows. `DecisionPath.codeOf_leaves`
gives `LeavesOK` on the branch the request takes, from `compileAt_sim` with the merged typing
over that branch's environments. The proof holds for any partition of the actions: it does not
depend on the class key. `codeOf_ok` also gives that the code compiles (`LeavesCompile`); `decisionProg_total` and
`fullProg_total` (§11.2) show that the programs are built after the typing pass, whatever the policies.

### 11.7 The policy set

`mergedFacts` (`Thm/Authorization/PolicyCorrect.lean`) gives `ItemOK` and
`LeafOK` from `compileAt_sim` and Cedar's `typecheck_policy_is_sound`.
`responseOf_stat` (`Thm/Authorization/ResponseP.lean`) reads Cedar's response
from the statuses. `isAuthorizedP_correct`, `decideProg_correct` and
`decideP_correct` compose the plans, the assembler and the VM theorems of
[`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §7. `outOfFuel` is excluded because
an assembled program halts within its size, which is below the VM's fuel.

## 12. The size of the generated code

The number of instructions of a compiled program is at most linear in the
size of the policies times `E`, and `E` is at most quadratic in the size of the
schema (`Thm/Size.lean`). The bound is a worst case; this
section states the bound, then describes where the code grows in practice.

<a id="def-nodes"></a>
**Definition 36 (Size of a policy set).** The *size* of an expression
(`exprNodes`) is its number of nodes. `N = policyNodes ps` is the sum of the
sizes of the `p.toExpr` of the policies of `ps`. `E` is the number of request
environments of the schema (Definition [1](#def-env)):

    E = schema.environments.length = Σ_{a ∈ schema.acts} |principal types of a| · |resource types of a|

summed over the action UIDs of the schema, with the entity types of the
`appliesTo` of each action (`environments_length`).

With `compilePolicySet ps schema kind mode = .ok cps`:

| theorem | bound on `cps.prog.prog.size` |
|---|---|
| `full_size` (`.full`) | `(E + 1) · (5N + 9·|ps| + 10) + 1` |
| `decision_size` (`.decision`) | `E · (5N + 12·|ps| + 11) + 1` |
| `environments_le` | `E ≤ (Σ_a (|principal types of a| + |resource types of a|))²` |

A `jmpAct` counts as one instruction; its table holds each action of the
schema at most once. The proof has one bound per layer.

<a id="def-cost"></a>
**Definition 37 (Cost of a merged typing).** For a list `ks` of shared
expressions, the *cost* of `m` (`cost ks m`) is `1` if `MTypedExpr.untyped m` is in `ks`,
and `5` plus the costs of the children of `m` otherwise.

- *Expressions* (`Thm/Compiler/Size.lean`). The code of `m` with the shared
  expressions `ks` has at most `cost ks m` instructions, and two fewer when `m`
  is not shared (`compileAtL_length`); hence `compileExpr` emits at most
  `5 · exprNodes (MTypedExpr.untyped m) − 2` instructions (`compileExpr_length`). A node
  emits at most three instructions of its own (`&&`: a conditional jump, a
  `jmp`, a `pushBool`), and jumping code at most one more than the node's
  cost. A candidate `s` emits its code and a `nip`. No node above `s` on the
  leftmost path is shared (Definition [12](#def-candidate)), so the first
  occurrence of `s` in the code of the node is a `dup`, and
  `cost (s :: ks) m + cost ks s ≤ cost ks m + 1` (`cost_bind`); the two
  instructions by which the code of `s` is below its cost pay for the `nip`
  and the `dup`.
- *Assembler* (`Thm/Program/Size.lean`). The assembled program has at most
  `IR.bound c` instructions (`assemble_length`): the bound of each expression
  plus at most four per node of `c` (`typeIs`: `loadVar`, `isType`,
  `jmpIfFalse`, `jmp`; a `uidIn` counts its `jmpAct` and its `jmp`).
- *The two paths* (`Thm/Pass/Size.lean`). Call a *leaf* of the code the code of a
  class of actions after its splits by type: a list of blocks (full) or a
  branch (decision). The classes of actions are disjoint and none is empty,
  and so are the groups of a split, so the leaves of the code are at most `E`
  (`width_classes`, `groupsOf_sum`). A leaf holds each policy at most once
  (`FullPath.codeOf_bound`, `DecisionPath.codeOf_bound`). The index of the pinned policies adds a
  `jmpAct` and a `jmp` per group, and a group holds a policy, so at most four
  per policy (two variables): the 4 of the 9 and the 12 of the table. In the full program the policies scoped to
  every action run once more, after the dispatch. In the decision program the forbids that every class shares are
  in the program once ([§8](#def-factored)); the bound is the same, since each leaf then holds fewer items
  (`splitFall_bound`, `DecisionPath.codeOf_bound`). In both programs the typing of an item
  has the nodes of `p.toExpr` (`mnodes_classTyping`, `restrict_size`): the decision
  program's item has exactly the expression of the policy.
  A block that is peeled (Definition [19a](#def-peel)) has at most the instructions of its
  unpeeled form (`peel_bound`: `5 * mnodes m + 5` in the full path and `+ 8` in the decision
  path, the bounds of `block_le` and `Pass.block_bound`, so the constants of the table are
  unchanged): each `guard` has the bound of its test and one instruction for its jump, and
  the five instructions of the `&&` node it replaces are not there.

**Where the code grows.** The bound counts every policy in every leaf, as if
each environment were its own leaf and every policy were live in each. The
two paths do not build that program. Within one copy of a policy the code is
linear: each node is compiled once, `if`, `&&` and `||` never copy a branch,
and sharing only replaces code with a `dup`. A policy is copied only into
several leaves:

- across classes of actions. In the full program, a policy is copied into the
  classes for which it is live (Definition [21](#def-live-action)), and a
  policy scoped to every action is compiled once, after the dispatch. In the
  decision program, a policy scoped to every action is in the branch of every
  class, unless it is a shared forbid ([§8](#def-factored)), and a policy whose typing differs between actions (an attribute whose
  type depends on the resource type) separates their class keys (Definition
  [30](#def-signature)). The decision program can then hold a policy once per
  class of actions, so on `k8s_authz` it has more instructions than the full program
  (762, [`DESIGN.md`](DESIGN.md) §6.3);
- across groups of a split, only where the split pays (Definitions
  [26](#def-pays-full), [33](#def-pays-decision)). A policy with no type scope
  is in every group of a split that is made.

The number of copies of a policy is the number of leaves in which it is live. It is bounded by
the leaves of the dispatch, which is in general far below `E` (the theorem above bounds it by `E`).

## 13. Modules

The library `CedarcSpec` (namespace `Cedarc`). `Exec/` holds what runs and no
theorem; `Semantics/` the semantics of structured code; `Thm/` the theorems,
one file per top-level topic with its lemmas in a directory of related name.
The two paths are independent (`FullPath.lean`, namespace `Cedarc.FullPath`, and
`DecisionPath.lean`, namespace `Cedarc.DecisionPath`): both build on
`IR.lean` (the combinators and the partitions of §5 and §6), `MergedTyping.lean` (the
typing of §2 and §3), `Tree.lean`, `Schedule.lean` and `Structure.lean` (the passes they share, namespace
`Cedarc.Pass`), and neither imports the other. `FullPath.lean` also builds on `ActionHolds.lean` and `Cost.lean`.

    CedarcSpec/
      Exec.lean              -- what runs; how to compile a policy set
      OptPasses.lean         -- Level, Step, PolicySim, ItemsSim, CodeSim; the steps of each level and the
                             -- fixed sequences as lists of steps (COMPILER_PASSES.md §5)
      OptPassesTransfer.lean, OptPassesTree.lean, OptPassesBytecode.lean, OptPassesFacts.lean
                             -- what the end-to-end theorems consume, kept along the steps of each level
      Exec/
        MergedTyping.lean    -- atype, ATree, Slim, Ann, slimRes, andSlim, notSlim, MTypedExpr, merge,
                             -- atypeAll, restrict (§3); typeIn, isTT, isFF, isBool (§2)
        Policy.lean          -- typePolicies, mergedIn, typeAllIn, rootTypes, checkRoot,
                             -- checkTyping, checkNames (§1.3, §3)
        Normalize.lean       -- rassocAt, rassocBody, candE, costE, andM, notM, rotR, rassocAtM,
                             -- rassocPolicyM, normMergedShare, spineSafe, cutIdx, splitPolicy,
                             -- splitPolicyM, normMerged, normAll (§3)
        Safe.lean            -- safeT, safeTC, guardsT, readsT (Definition 4)
        Compiler.lean        -- compileAt, condAt, cands, compileExpr (§4)
        IR.lean              -- IR.Code, dispatchIn, uidChain, pinOf, pinnedGroups, groupByKey,
                             -- largestLast, envActions, envsOf, groupsOf, splitVars, typeChain
                             -- (§5, §6)
        Tree.lean            -- Item, index, Tree, lowerTree, indexTree, splitTree, leafItems (§5, §6, §7)
        Schedule.lean        -- the order of the items of a leaf: schedule, mapLeaves (§7);
                             -- cut, runForbids, runPermits (§8)
        ActionHolds.lean     -- scopeHolds, actionHolds, mayHold, mustHold (§7)
        Structure.lean       -- the block of an item and its handler: scopeOnly, dropAction,
                             -- needsHandler, annSafe, safeAnns, peel, handledRes, block, fullBlock, classTyping,
                             -- classBlock (§7); annFF, dropped, safeItem, stops, stop, handledStop,
                             -- DecisionPath.block (§8)
        Simplify.lean        -- rewrites of IR.Code: Code.same, chainOf, chainBuild, mergeEq, mergeChain,
                             -- mergeAction (§8, classes with equal code)
        Rewrite.lean         -- dedupPolicy, retypeWith, dropDom: the rewrites of the steps (COMPILER_PASSES.md §5)
        Steps.lean           -- the fixed sequences of steps as functions: fullPolicy, decisionPolicy,
                             -- decisionItems, decisionCode3, progCode, dropNopJumps (§1.2)
        Cost.lean            -- the cost model of the full path's splits: scopeFF, liveFor,
                             -- blockMin, paysFull (§7); testCost and paysPinned are in IR.lean,
                             -- shared with DecisionPath.lean
        FullPath.lean        -- the full path (namespace `FullPath`): Mode, actionClasses, liveRefine, splitFull,
                             -- classTree, dispatchTree, falseEverywhere, fullTree, arrange, codeOf (§7)
        DecisionPath.lean    -- the decision path (namespace `DecisionPath`): restrictItem, profile, classKey, saving, pays,
                             -- branchTree, branchFall, splitBranch, perAction, classItems, classList,
                             -- sharedPositions, splitFall, factoredTree, decisionTree, codeOf, code (§8)
        Assemble.lean        -- asm, assemble (§9)
        Authorizer.lean      -- fullProg, decisionProg, compilePolicySet, compileDecision,
                             -- compilePolicySetEncoded (§1.1); envsLive, templateBlock,
                             -- templateDecisionBlock, forbidsProg, compileSetT, compilePolicySetEncodedT,
                             -- linkTypesSection, compilePolicySetEncodedH (§1.4)
        TInput.lean          -- TInput, TInput.linked (§1.4)
        Read.lean            -- Read.R, the reader of compileRelink and decodeSchema
        Relink.lean          -- TInput.relinked, FreshIds, splitPolicySet, decodeLinkTypes,
                             -- addedRow, compileRelink (§1.4)
        SchemaCheck.lean     -- compileSchema, encodeSchema (§10)
        SchemaDecode.lean    -- decodeSchema, uidValidIn (§10)
        SchemaDecompile.lean -- decompileSchema, typePoliciesC, compilePolicySetEncodedHC (§1.1)
        Provenance.lean      -- FromCompileSchema, IdIsTablesHash, ProvenanceHypotheses (§1.1)
        Checked.lean         -- addActions, checkStore, isAuthorizedChecked, decideChecked (DESIGN.md §4)
        Template.lean        -- trueified, failEnvs, slotFF, linkValid, slotCandidates,
                             -- hasValidLink, slotTypes, linkTypes, linkTypeCheck (DESIGN.md §9.3, §1.4)
      Semantics/
        IRSem.lean           -- Code.exec, stat (§5)
        TreeSem.lean         -- holds: the meaning of a dispatch tree without early exit (§8, §11.6)
      Thm.lean               -- index of the top-level theorems (DESIGN.md §3)
      Axioms.lean            -- #guard_msgs on the axioms of the top-level theorems
      Thm/
        Authorization.lean, CheckedAuthorization.lean, Evaluation.lean, Compiler.lean,
        Compilation.lean, MergedTyping.lean, SchemaCheck.lean, Size.lean,
        Template.lean, SchemaDecode.lean, SchemaDecompile.lean, Relink.lean, Union.lean  -- the top-level theorems
        Read.lean            -- Reads, Ext: the reader against the writers
        ListLemmas.lean      -- forall₂_length
        MergedTyping/        -- Agree, Subst, Slim, All (§11.1)
        Compilation/         -- CompileTotal, Validated (§11.2)
        Compiler/            -- CompileRun, EraseOps, EraseTyped, Safe, SafeGuard (Definition 4),
                             -- CompileCorrect (§11.3), Size (§12)
        Program/             -- Assemble (§11.4), Forward (COMPILER_PASSES.md §5.1), Size (§12)
        Pass/                -- Blocks (§5, §6), Tree (§5), Pinned (§6.1), Full (§11.5), Peel (§11.5),
                             -- Order, DecisionTree, Factor, Decision (§11.6), Merge (§8), Simplify (§8), Size (§12)
        Authorization/       -- PolicyP, ResponseP, PolicyCorrect (§11.7), TemplateCorrect (§1.4),
                             -- Normalize, NormalizeP, NormalizeTyped (§3), StepsP (COMPILER_PASSES.md §5)
        SchemaDecompile/     -- Decompile (decompileSchema_compileSchema)
        Evaluation/          -- InputOK, VMCorrect (DESIGN.md §3)
        Template/            -- LinkScopes, Link (DESIGN.md §9.3), Blocks, Compile,
                             -- HasValidLink (§1.4), LinkTypes (linkTypes_iff)
        SchemaDecode/        -- RoundTrip (decodeSchema_encodeSchema, uidValidIn_iff)
        Relink/              -- Shift, Split, LinkTypes, Compile (compileRelink_eq)

`Cli/Cedarc.lean` is the `cedarc` executable: it reads a protobuf
`ValidationRequest` (the schema and the policies, as `ValidationRequestT`,
`CedarxProto/TInput.lean`, which keeps the templates and links), builds
`TInput.ofProto`, and writes the compiled policy set or the compiled schema. In the
metadata of the compiled policy set ([`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §4.2) it
writes the SHA-256 hash of the input file (`Cli/Sha256.lean`) and the string
given with `--payload`; with templates, the links section holds the SHA-256 of
`Wire.linksDigestInput` of the compiled rows, and section 2 the link types.
With `--relink` it reads a compiled policy set, a compiled schema and a protobuf
`PolicySet` of links, and runs `compileRelink`. The Rust `cedarc`
(`cedarc/src/main.rs`) has the same modes and exit codes. When its kernel returns, the bytes it
writes are those of the Lean functions (`rust_cedarc_policy_set_encoded`, `rust_cedarc_schema`,
`rust_cedarc_relink`); [`CEDARC_RUST.md`](CEDARC_RUST.md) describes it and its proofs.
