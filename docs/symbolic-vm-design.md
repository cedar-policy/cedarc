# Design: a symbolic VM for cedarx programs

cedarz is the symbolic VM, with two implementations ([`DESIGN.md` Definition 1](DESIGN.md#def-components)).
cedarz-spec, in Lean, is in `spec/CedarzSpec/Exec` (`runSym`), with its soundness proof in
`spec/CedarzSpec/Thm` (`runSym_sound`, and `concrete_consistent`/`abstracts_consistent` for non-vacuity,
§10). Its stack holds terms, a concrete value being a literal term, and its terms are trees compared
structurally (§3), so `large_context` (100 long conjunctions) times out in the Lean differential test
with any unknown. The Rust VM `cedarz/` (§11) holds cedarx cells and hash-conses its terms in an arena.
In both, the unknowns of the input are terms in the partial store and request (§2.1,
[Definition 1](#def-partial-input)), and the reducer is stage 1 plus the boolean rules on boolean-sorted
terms (§6). The Rust reducer is proved to simulate the Lean one (§12.4). Neither VM has a budget or an
interrupt.

§12 verifies the Rust VM. Verus verifies the kernel `cedarz/kernel`, its Aeneas translation typechecks,
and the Lean simulation proof is done: if `run_sym` returns leaves ([Definition 3](#def-leaf)), they decode
to those of `runSym`, so `runSym_sound` applies to them (§12.4). For a program decoded from a compiled policy set
and a concrete request and entities that conform to the schema, are canonical and are consistent with the
partial input ([Definition 2](#def-consistent)), some leaf's guard holds and every leaf whose guard holds
evaluates to the policy statuses (full program) or to Cedar's decision (decision program). The theorems
are not end to end: the partial input and the reading of the leaves are assumed or unverified, and a model
of Aeneas could make the theorems vacuous (§12.5).

Section numbers prefixed with C refer to [`COMPILER_DESIGN.md`](COMPILER_DESIGN.md), with B to
[`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md), and with D to [`DESIGN.md`](DESIGN.md). Definitions of
[`DESIGN.md` §1.5](DESIGN.md#15-definitions) are cited as `DESIGN.md` Definition n: conform (9), canonical (10) and closed (11).

## 1. Goal

A VM that loads and runs the same compiled policy sets as cedarx (the full program and the
decision program, C7–C9 and B4), on an input where any part of the request or of
the entity store may be unknown. Where the concrete VM computes a value, the
symbolic VM computes a term over the unknowns; where the concrete VM branches,
the symbolic VM may follow both sides under a guard.

Requirements:

- The compiler, the format of the compiled policy set and the loaders are unchanged.
- Anything the VM reads may be unknown, including the action (§2).
- Errors are branches (§5), so terms are total and error paths collapse at a
  handler.
- The state is data, with no host closures and no references into the store, so a run could be
  stopped, the unknowns in the guards resolved, and the run continued. No interrupt is built
  (§9).
- Lean first (a semantics, an executable VM, a soundness theorem), then Rust,
  as for cedarx.

## 2. Unknowns are the VM's queries

The VM reads its input only through a few instructions. Each read is a query:

| query | answer | instructions |
|---|---|---|
| `var v`, `v ∈ {principal, action, resource, context}` | a value | `ldvar_` |
| `exists e` | bool | `getatr`, `hasatr`, `hasatc`, `gettag`, `hastag` on an entity |
| `has r a` (record or entity `r`) | bool | `hasatr`, `hasatc`, `getatr` |
| `attr r a` | a value | `getatr` |
| `hastag e t` | bool | `hastag`, `gettag` |
| `tag e t` | a value | `gettag` |
| `in e₁ e₂` | bool | `inuids` |

`istype` and `eqcell` on entities need no query: a UID's type and eid are part
of the UID value, which is either concrete or a term.

The arguments of a query are values or terms, so a query can depend on another
one: `attr (attr (var principal) "manager") "dept"`. This is SymCC's encoding of
attributes as uninterpreted functions, with the VM's reads as the function
symbols. A query is a term: the read's operator applied to its arguments
(`app (getAttr a) [t]`, `app exists [t]`, §3).

<a id="def-partial-input"></a>
**Definition 1 (Partial input, unknown).** A *partial input* is a request and a store whose values may be
unknown (`PRequest` and `PStore` in Lean, `PInput` in Rust, §2.1). An *unknown* is a value the partial
input does not give. A value unknown to the input is the term `hole n`, where `n` numbers the unknown and
`σ : Nat → Value` gives each its value on a concrete input; a fact the input leaves open is the term of
the read that asks for it (§2.1).

A partial input answers some queries and not others. A concrete input (a request and entities) answers
every query.

<a id="def-consistent"></a>
**Definition 2 (Consistent).** A concrete request `req` and entities `es` are *consistent* with a partial
input `(preq, pst)` under `σ` when `Consistent σ es preq pst req` holds (`Thm/Defs.lean`): each variable
of `preq` is a well-formed term (`WF`) that evaluates under `σ` to the value `req` has; each entity the
store lists agrees with `es` on existence, attributes, tags and ancestors (`EntOK`); an entity the store
does not list does not exist in `es` when the store is not open; and, when the store carries the tables of
a compiled schema, `Cedarc.Schema.checkEntities` accepts `es` with them (`StoreOK`). In short, `req` and
`es` agree on every query the partial input answers.

### 2.1 The partial store and request

The partial store is the concrete store (B5.3, `CedarxSpec/Exec/Store.lean`;
`cedarx/src/store.rs`) with unknowns in two places: in values, and as open
flags on the tables. A concrete store is a partial store with no unknown
values and no open flags.

**Values.** A value of the input is concrete or a term. Three kinds of term
are specific to the input (`hole`, `orec` and `uidh` in `Exec/Term.lean`;
`Node::Hole`, `Node::Orec`, `Node::Uidh` in the kernel):

- `hole n` is any value. The loader numbers the holes of the store and the
  request; `n` names the unknown, and the term for it is `hole n` (§3).
- `orec` is a record whose listed fields are as given and whose other fields
  are unknown: absent or present with an unknown value. The context with only
  some attributes known is an `orec`.
- `uidh` is a UID whose eid is unknown. It answers `istype`, and an equality
  with a UID of another type, without the eid.
- A record whose fields are known to be among a few, each there or not, is an
  `ite` of records: `ite(b₁ == true, R₁, R₂)` and so on, one boolean hole per
  field whose presence is unknown, the leaves the records with exactly the
  chosen fields (`PInput::maybe_record`). This states what `orec` cannot: a
  field known absent next to fields that may be there. It costs 2ⁿ records
  for n such fields. `has` and attribute reads go through such a tree of at
  most `iteDepth` (8) levels whose leaves have known fields (`recTree`,
  `hasTree`, `attrTree` in `Exec/VM.lean`; `rec_tree`, `has_tree`,
  `attr_tree` in the kernel): the read on each leaf, joined with `mkIte` on
  the conditions. A `getatr` raises `AttrDoesNotExist` under the negation of
  the `has` it builds. `has a.b.c` (`hasChainT`) reads through any `ite`,
  since its result is only used where the read does not raise. `WF` of an
  `ite` is that of both branches (`Thm/Defs.lean`). An entity's attribute
  and tag tables cannot be an `ite`: a listed entry is present whenever the
  entity exists.
- A `hole` can appear anywhere a value can except as a set element: a field of a
  record, the whole context, the action, a whole set.
- **Sets.** A set in the input is concrete or a `hole`. A set of known size with some elements unknown is
  not available: a known size means the elements are distinct, and `Consistent` has no condition that the
  holes take values distinct from each other and from the concrete elements. Sets that `mkset_` builds at
  run time from term cells are terms, since their size depends on which elements are equal; a concrete
  set is canonical (B5.2).

**Entities.** An entry has the fields of the concrete store's `EntityEntry`,
with terms for values; each table has an open flag, and so has the store
(`PStore`, `Exec/Input.lean`; `attrsOpen`, `tagsOpen`, `ancOpen` and `isOpen`):

| field | listed entries | flag set: the others are |
|---|---|---|
| `attrs` | present, value given (may hold holes) | unknown: absent, or present with an unknown value |
| `tags` | likewise | likewise |
| `ancestors` | ancestors | unknown: each other UID may or may not be an ancestor |
| `exists` (per entry) | the entity exists | (with the flag) its existence is unknown |
| store: `isOpen` | the listed entities | unknown; without it they do not exist |

**Request.** The four variables are terms (`PRequest`): any of them may be a
`hole`, a `uidh`, or hold holes; the context may be an `orec`. An unknown
action is a `hole` or a `uidh` of type `Action`.

**Queries.** A read is answered from the store when its arguments are concrete
and the tables say so; otherwise the VM builds a term:

- reading a value position that holds `hole n` gives the term `hole n`;
- a read whose answer the tables leave unknown (an unlisted attribute of an
  open table, an unlisted ancestor, the existence of an unlisted entity of an
  open store), or whose arguments are not concrete, gives the term of the
  read, `app o args`.

So unknowns have two names: `hole n` for a value the input left out, and the
term of a read for a fact the input left open or that depends on a term. Resolving them
answers both: a value per hole, and a store or request that answers more
queries.

What a partial store cannot say: that one listed attribute may be absent while
its value, if present, is known. An open table covers it with an unknown
value.

**The compiled schema's tables.** The store may carry the tables `cedarc
--schema` writes (`CompiledSchema`, `CedarxSpec/Exec/SchemaTables.lean`;
`KSchema` in the cedarx kernel, read by `decode_schema`; `PInput::set_schema(&set, cesc)`, which also
refuses a `.cesc` whose schema id differs from that of the compiled policy set).
They state what holds of every entity of a type, and the VM uses them where
the store does not answer: an entry of an open table, an entity the open
store does not list, and an entity whose UID is a `uidh`. For an entity of
type `T`:

| read | the tables say (`Exec/Input.lean`) | the VM gives |
|---|---|---|
| `u has a` | `a` required for `T` (`attrBy` = `some true`) | `exists u` |
| `u has a` | `a` not an attribute of `T` (`some false`) | `false` |
| `u.a` | `a` required | the read, raising `EntityDoesNotExist` where `¬exists u` |
| `u.a` | `a` not an attribute | `EntityDoesNotExist` where `¬exists u`, else `AttrDoesNotExist` |
| `u.hasTag k` | `T` has no tags (`tagBy`) | `false` |
| `u in v` | `v`'s type is not an allowed ancestor type of `T` (`ancBy`) | `false`, or `u == v` for a `uidh` when `v` has type `T` |

On a literal UID these go through `entryT`'s open branches (`openT`); on a
`uidh` through `uidhHas?`, `uidhGet?`, `uidhTag?` and `uidhIn?` in
`Exec/VM.lean` (`uidh_has`, `uidh_get`, `uidh_tag`, `uidh_in` in the kernel).
Both paths read the store's tables as `s.schema.bind (attrBy · ty a)` and so
on. The kernel finds a type's entry with the search the cedarx kernel runs on the
compiled schema (`schema::find_entry`), on the key of a literal UID, and for a `uidh` on the
key of the UID of its type with the empty eid (`ty_key`, `ty_by`), so that
one search and its proof serve both.
An entity type the tables have no entry for (an action type) gets no answer.
The answers hold of every store that passes `checkEntities` with the tables
(`attrBy_sound`, `tagBy_sound`, `ancBy_sound` in `Thm/Schema.lean`), and
that is the hypothesis the soundness theorems take (`StoreOK.schema`, a field of `Consistent`). The
cedarx kernel's checker establishes it: `schema_side`
(`CedarzProofs/Artifact.lean`) composes `decode_schema_correct` and
`check_entities_sound`. For the bytes `compileSchemaEncoded sid sch` writes and the `ks` that
`decode_schema` returns on them, it gives a `cs` with `SchemaR (some ks) (some cs)`, and
`checkEntities cs es = true` whenever `check_entities ks st ix` returns `true` on a packed store related
to `es` (`IxOK`, `IndexSem`, `EntAt`), with `es` canonical (`EsCanonical`), a well-formed map and with
well-formed ancestor sets. So a store the kernel's `check_entities` accepts meets `StoreOK.schema` for the
tables decoded from `cedarc --schema`'s bytes. Nothing ties
those bytes to the schema of the compiled policy set; the theorems do not need
it, only that the concrete store passes the checks of the compiled schema the
store carries.

The converter from TPE's `PartialRequest` and `PartialEntities` is
`cedarz::tpe::from_tpe` (`cedarz/src/tpe.rs`). It maps an unknown eid to
`uidh`, an unknown context or unknown attributes to the record of the
schema's required fields with unknown values (open if a field is optional),
unknown tags and ancestors to an empty open table (closed if the schema
allows none), and sets the store's `is_open` flag (TPE does not say that an
entity absent from `PartialEntities` does not exist). §15 compares the two;
every TPE input converts. The store can also be built
directly.

## 3. Values and terms

The Lean VM's stack holds terms (`Term`, `Exec/Term.lean`); a concrete value
is the term `lit v`, with `v` the erased Cedar value. Terms are trees, compared
structurally (`Term.beq`). The Rust VM's stack holds cedarx cells (tag and
payload, payload into the arena) and `sym t` cells, with `t` an id in a term
arena (`Node`, `kernel/src/term.rs`). There terms are hash-consed: a node is
built once, and two ids are equal exactly when the terms are equal (§12.2).
The nodes are the same in both:

- `lit v` — a concrete value (in Rust, a cell);
- `hole n`, `uidh n T`, `orec n fs` — the unknowns of the input (§2.1);
- `record fs`, `set ts` — a record or a set built from terms;
- `app o ts` — an operator applied to terms: every pure operator of B4.1
  (`eqcell`, `lssint`, `addint`, `setcon`, `strlik`, `istype`, the extension
  opcodes, …) and the reads of §2 (`getAttr`, `hasAttr`, `getTag`, `hasTag`,
  `in`, `exists`);
- `fails o ts e` — the boolean "`o` on `ts` raises `e`" (§5);
- `ite c t e`, `not c`, `and a b`, `or a b`; `true` and `false` are
  literals.

A term carries no Cedar type. The opcode carries what the VM needs
(`declss` against `lssint`), and the input's typing is a hypothesis of the
theorem, as for cedarx.

Literals carry the tag of their cell. Decimals, datetimes and durations have
their own tags (7, 8, 9) and an `Int64` payload, as integers (tag 1) do, so a
literal decimal is a decimal and not an integer: `pshnum t i` pushes one, and
the conversions (`dumsec`, `dusecs`, …) and `dtoffs`, `dtsinc`, `dttime` give
their results the tags the cedarx kernel gives them. The Lean VM holds the
Cedar value (`numLit` in `Term.lean`), and the Rust VM folds an operator on
literals with the kernel's own operand checks (`nums`, `cmps`, `num1`), so a
literal of the wrong tag is a fault in both. The printer reads the kind of a
literal from its tag (`cedarz/src/pretty.rs`).

Terms are total. `app addint [x, y]` is the wrapped sum; it is only
meaningful under the guard `¬fails addint [x, y] arithBoundsError` that the
step adds (§5). `app (getAttr a) [r]` is some value; it is only meaningful
under `app (hasAttr a) [r]`.

## 4. State and step

A state is `(pc, guard, stack, res, hnd, err)` (`SState`), the concrete VM's
state (B3.2, `PState`) on terms, plus a guard; `hnd` holds the handler's target
and height. The machine is a worklist of states and, in Rust, the term
arena.

The worklist is ordered by pc. All jumps go forward (C9), so when the
smallest pc is taken, every state that will reach that pc is already in the
worklist; merging (§7) happens then.

One step of a state:

- **Concrete operands.** Run the cedarx instruction.
- **A read.** Build the query. If the store answers it (§2.1), the answer is a
  concrete value, or the term the store holds; if the guard's facts (§6)
  answer it, likewise; otherwise the result is the term of the read.
- **A pure operator on a term operand.** Push `app o …`, after the reducer
  (§6). No branch.
- **A jump on a term `c`.** Two successors: `guard ∧ c` at the target or the
  fall-through, and `guard ∧ ¬c` at the other. A successor whose guard reduces
  to `false` is dropped.
- **An operator that may err on a term operand** (§5). Two successors: the
  error one, which raises as the concrete VM does (to the handler, or ends the
  run with `err`), and the non-error one, which continues.
- **A fault.** A concrete cell with the wrong tag for its opcode cannot occur on
  a well-typed input (B5.1), so a state that faults is dropped. With an unknown
  action, a state of the wrong class never reaches code typed for another
  class after a dispatch; the rule drops such a state if it does.
- **`haltpg`** ends the state; its guard and slots go to the result.

<a id="def-leaf"></a>
**Definition 3 (Leaf).** A *leaf* is what an ended state leaves in the result: a guard and an outcome
(`Leaf` in `Exec/VM.lean`, `vm::Leaf` in the kernel). The outcome is the result slots (`SOut.done`, from
`haltpg`), an uncaught error (`SOut.err`) or a value (`SOut.ok`, from `retval`). On a concrete input
and `σ`, a leaf *holds* (`Leaf.Holds σ es`) when its guard evaluates to true, and `Leaf.evalOut σ es` is
its outcome with the terms evaluated. A run returns a list of leaves, or none when the term arena is full
(§12.4).

`ldvar_ action` on an unknown action gives its term. The dispatch `jmpact`
(C9) then compares the term with each UID of its table in order and forks on
each equality (`actJump`, `act_jump`): the state for entry `A` has the fact
`action == A` and jumps to its target, the last one goes to the default. Each
class of actions runs as one or more states. `jmpuid` (BYTECODE_DESIGN.md
§4.4) is the same on the term of the principal or the resource: the VM forks
on `principal == U` for each UID of the table, so a table of `n` UIDs gives
`n + 1` states on an unknown principal.

## 5. Errors as branches

For each instruction that can raise, the error condition on symbolic operands
is a term:

| instruction | raises when | error |
|---|---|---|
| `getatr a` on an entity `e` | `¬exists e ∨ ¬has e a` | `entityDoesNotExist` / `attrDoesNotExist` |
| `getatr a` on a record `r` | `¬has r a` | `attrDoesNotExist` |
| `gettag` | `¬exists e ∨ ¬hastag e t` | `entityDoesNotExist` / `tagDoesNotExist` |
| `hasatr`, `hastag` on an entity | never (absent entity: `false`) | |
| `addint`, `subint`, `mulint`, `negint` | the overflow (`fails`) | `arithBoundsError` |
| `dtoffs`, `dtsinc`, `dtdate` | the corresponding overflow | `extensionError` |

A `getatr` on an entity with two causes splits into up to three states (does
not exist; exists and has no `a`; has `a`). The two error states differ only in
`err`, and in the decision program `err` is never read.

The error successors of one policy all go to its handler at the handler's
height, which is 0 for every compiled block (B5.2). They arrive with
equal (empty) stacks and merge there (§7), so the number of error states after
a handler is one per value of `err` at most, and one in the decision program.

## 6. Guards and the reducer

A guard is a boolean term in the same arena. It has two parts:

- `facts`, a set of literals `(t, b)`: "term `t` is `b`". A literal is added
  each time the state forks on `t`.
- `rest`, a boolean term: the disjunction left by merges (§7), `true` when
  there was none.

`facts` extends the partial input locally: a query whose term is in `facts`
is answered from it, and a term equal to a literal's term reduces to its
boolean. An equality literal `(eqcell x lit, true)` answers `x` itself, so
after the dispatch forks on `action == A`, `var action` is `A` in that state and
the code after it runs concretely.

The reducer runs on every term built, before hash-consing it. The reducer is
an optimization: the step is correct with the identity as reducer, since a
state whose guard is unsatisfiable but not `false` is only extra work (below).
The rules are the constant and structural rules (stage 1) and the boolean
rules, restricted to boolean-sorted terms.

Stage 1:

- constant folding, using the concrete operators of cedarx;
- `true` and `false` as units and absorbers of `∧`, `∨`, and in `ite`, `¬`;
- rewriting under `facts`, by exact term match: a term that is the term of a
  literal becomes its boolean, and a literal `(eqcell x A, true)` with `A`
  concrete replaces `x` by `A`. With an unknown action, this makes the action
  concrete after the first dispatch test it passes, and the later tests fold.

Boolean rules. The whole reducer is in `spec/CedarzSpec/Exec/Reduce.lean`
(`mkNot`, `mkAnd`, `mkOr`, `mkIte`, `factTerm`, `guardOf`, `norm`), its lemmas in
`spec/CedarzSpec/Thm/Reduce.lean`, the Rust in `cedarz/kernel/src/reduce.rs`
(`mk_not`, `mk_and`, `mk_or`, `mk_ite`, `facts_and`, `norm`), and the
simulation proofs in `cedarz/verif/CedarzProofs/Reduce.lean` (builders) and
`Norm.lean` (`norm`). Without a schema, `t == false`
and `!t` are the negation of `t` only when `t` is a boolean, and `t || t ==
false` is false when `t` is a string. The rules apply to terms that are
booleans on every input (`Term.isBool`): an `app` of an operator that returns
a boolean (`Op.boolRes`: `!`, `==`, `<`, `<=`, `in`, `contains*`, `has`,
`hasTag`, `exists`, `is`, `like`, `isEmpty`, the decimal comparisons and the
ip predicates), a `fails` condition, and the connectives. On those:

- `compl t u`: `t` is `u == false`, `!u`, or `!u` written as the `notbol`
  operator, or the converse. `mkNot` of a negation is the negated term.
- `excl t u`: complements, or two `fails` of the same operation and operands
  with different errors. `mkAnd` of two exclusive terms is `false`.
- `implies t u`: `t == u`, or `u` is the negation of a term exclusive with `t`.
  `mkAnd a b` is `a` when `a` implies `b`; `mkOr a b` is `a` when `b` implies
  `a`, and `b` when `a` implies `b`.
- `mkOr a b` is `true` when a disjunct of `a` is the complement of `b`.
- Resolution: `mkOr` of two conjunctions that are equal but at one position,
  where they are complements, is the conjunction without that position.
- Absorption of a complement: `x || (!x && y)` is `x || y`, and `(x && y) ||
  !y` is `!y || x`. The conjuncts of one side that are complements of a
  disjunct of the other are dropped.
- Factoring (`mkOr` over `mkOr1`, which has the other `||` rules): when the
  two sides share conjuncts `cs`, `(cs && ra) || (cs && rb)` is `cs && (ra ||
  rb)`, and `cs` when `ra` or `rb` is empty (absorption). Resolution then
  applies to `ra || rb`.
- Self-subsuming resolution (`strengthen`): in `(!x && A) || (x && B)` with
  the conjuncts of `B` among those of `A`, `!x` is dropped from the left side,
  and symmetrically.
- `mkAnd a b` with `b = b₁ && b₂` checks `excl` and `implies` against `b₁`.
- `t == true` is `t`, and `t == false` is `u` when `t` is the negation of a
  boolean `u` (`eqBool?`, in `symEq` and in the literal of a fact, `factTerm`):
  a fact `(!exists(e), false)` is written `exists(e)`.
- `ite c (ite c t e) e'` is `ite c t e'`, `ite c t t` is `t`, `ite c true
  false` is `c` for a boolean `c`, and `ite c false true` is `mkNot c`
  (`iteBranch`, `mkIte`).

A guard is built as `f₁ && (f₂ && … && rest)` (`guardOf`), so that the facts
and `rest` are on the right spine that `conjs` reads.

The conjuncts and disjuncts are read down one spine of nested `&&` (the right
one) and `||` (the left one, where `mkOr` accumulates), at most `spine = 16`
levels deep, while both sides are boolean-sorted. The bound keeps each
builder linear in the operands. There is no normal form: the rules see the
terms as the merges built them. `(c && b && a) || (!c && b && a) || (!b && a)`
reduces to `a` when it is built from the left, and is left as is when it is
built as `x || (y || z)`, since resolution compares two conjunctions and not a
conjunction with each disjunct of a chain (§13).

The reducer uses no schema information: the compiled policy set does not carry the entity
type hierarchy or the attribute types, and the reducer does not assume them.
What the schema says enters through the store, as the answers of entity reads
(the compiled schema's tables, §2.1).

The reducer only rewrites a term into an equal one, for every input
consistent with the partial input and the state's facts. It is not a decision procedure: a
guard that is unsatisfiable but not reduced to `false` keeps an infeasible
state alive, which costs time and is sound.

## 7. Merging at policy boundaries

States at the same pc merge only when their stacks are equal (equal terms; in
Rust, equal cells, term cells by id) and their handlers are equal. The
merged state has:

- guard: `facts₁ ∩ facts₂`, and `rest` = `(facts₁ \ facts₂ ∧ rest₁) ∨ (facts₂ \
  facts₁ ∧ rest₂)`, reduced;
- `res` and `err`: `ite g₁ x₁ x₂` per slot, where they differ;
- the same stack.

No `ite` is ever built on a stack cell. Stacks are equal mostly where they are
empty: at the end of a policy's block, at a handler, and at the targets of the
jumping code of a condition (C4.2, `condAt`), which pushes nothing. Inside an
expression, states fork and do not merge.

This follows from where the work is: compiled policy sets have many policies with small
expressions. Merging at policy boundaries keeps the number of states entering
each policy at one per class of actions (one if the action is known), and the
forking inside one expression is bounded by that expression's conditions. A
chain `a && b && c` compiled with `condAt` forks once per conjunct and its
`false` successors merge at the failure target, so it gives a linear number of
states; the worst case, a nesting of `if` or value-form connectives, is
exponential in the depth of that one expression.

Nothing bounds that worst case: there is no budget (§9).

## 8. The two programs

**The decision program** (C8, `DecisionPath.lean`). A block is `expr m; cond
stop skip`, under `handle _ skip` unless it cannot err, and `stop` is `haltpg`
for a forbid and `lit true; setres 0; haltpg` for a permit. With symbolic
inputs:

- the states that reach a forbid's `stop` end with Deny, those that reach a
  permit's `stop` with Allow, those that reach the final `haltpg` with Deny;
- an erroring policy is unsatisfied: its error states go to `skip`, at the
  block end, and merge with its `false` states;
- at a block end the states have empty stacks and equal slots (slot 0 is only
  set right before a halt), so they merge into one state per class of actions,
  with only the guard changing.

The result is `Allow` under `∨ guards of the permit halts` and `Deny`
otherwise. If every remaining guard reduces, the decision is known.

**The full program** (C7, `FullPath.lean`). Every policy runs (in its class of
actions); slot `k` gets `stat` of the policy. The error states of a policy
arrive at its handler with different `err` (2–7), so the merged `err` is an
`ite` and `seterr k` stores it into slot `k`. The result is the slots, each a
term over statuses, and the guards of the final `haltpg`.

The full program costs more: one term per slot, the error kinds
distinguished, and no early end.

## 9. Interrupts and budget

The VM has no budget and no interrupt. A policy whose conditions nest `if` or value-form connectives
deeply makes the run exponential in the depth of that one expression (§7), and nothing stops the run. The
machine's state is data: the worklist (each state with its pc, guard, stack, slots and handler), the term
arena and the query table. It holds no host closures and no references into the store.

## 10. Lean

What is implemented and proved (`spec/CedarzSpec`). The executable VM runs on
Cedar values; the Rust VM, which runs on packed cells and an arena of terms,
is proved to simulate it (§12).

- **Invariant** (`Thm/Sound.lean`, `Inv`), for a concrete input `I`
  consistent with the partial input (`Consistent`, `Thm/Defs.lean`): every live
  state whose guard holds under `I` evaluates to a state the program machine
  reaches from its initial state (`Rep`, `Reach`); every emitted leaf whose
  guard holds evaluates to the outcome of such a state; and some live state or
  leaf has a guard that holds. It does not need "exactly one": a merged state
  whose guard holds takes the values of one of its parts (`mergeAll_sound`),
  and the program machine is deterministic. Well-typedness is not a
  hypothesis either: the theorem assumes that the program machine ends neither in a fault nor out of
  fuel (`hf`, `ho`), which the cedarx theorems on the program machine (D3) establish for conforming inputs.
- **Theorem** `runSym_sound`: if the symbolic VM on the packed form of an
  assembled program whose seeded literal arena is below 2³² bytes (`hfits`) ends with leaves `ls`,
  and `prun` ends with an outcome `o` that is neither a fault nor out of fuel, then some leaf of `ls`
  holds under `I` and every leaf that holds evaluates to `o`. The theorem is about runs from `pc = 0`; the VM has no resumption (§9).
- **Non-vacuity** (`Thm/NonVacuous.lean`): `concrete_consistent` (a concrete
  input is consistent with itself as a partial input) and
  `abstracts_consistent` (a partial input obtained from a concrete one by
  abstraction steps, `Abstracts`, is consistent with it); both take well-formed attribute and tag maps
  for the entities (`hwf`).
- There is no Lean symbolic VM over packed cells and an arena of terms, as
  `go` is for cedarx-spec: §12 relates the Aeneas translation of the Rust VM,
  which works on packed cells and an arena, to `runSym` directly.

## 11. Rust (`cedarz/`)

The VM is the crate `cedarz/kernel` (`cedarz_kernel`), the Rust counterpart of
`CedarzSpec/Exec`, with the same functions and cases (`run_sym`, `branch`,
`finish_op`, `act_jump`, `merge_into`, …), written in the Rust subset of the
cedarx kernel and generic over its index (§12). Concrete values are kernel
cells, terms are hash-consed (§3), and the operators on literals are the
kernel's, made `pub` for it (`cedarx_kernel::exec::op_in`, `op_contains`,
`op_contains_set`, `op_tag`, `op_get_attr`, `op_has_attr`, `op_mkset`,
`op_mkrec`, `op_ip_range`, and the integer helpers `add_or`, `ints`, `val_of`,
…; visibility only), as are the byte and schema helpers of §12.2. There is
no budget and no interrupt.

The crate `cedarz` builds partial inputs (`input.rs`, and `tpe.rs` from TPE's),
runs the kernel with `FastIndex` (or `SimpleIndex`), reads cells (`term.rs`),
prints terms as Cedar-like text (`pretty.rs`), and evaluates terms on a
concrete input for the tests (`eval.rs`); it has no run loop of its own.

Tested (`cedarz/tests/differential.rs`) on the 13 fixtures of the cedarx
differential test, 40 requests each, the concrete input and 4 random partial
inputs per request: on the concrete input, one leaf with cedarx's slots; on
the partial ones, the invariant of §10 evaluated on the concrete input; and
every run made on both `FastIndex` and `SimpleIndex` gives the same leaves, id
for id, and the same number of terms. On odd trials the store carries the
compiled schema's tables, when the fixture's store passes its checks. All
hold. `tests/schema_facts.rs` tests the reads the tables answer, and
`tests/catalog.rs` the catalog (§13); the three share the setup and the
check of the leaves (`tests/common/mod.rs`, `cedarz::eval::holding`).

Policies of 45 or more conjuncts do not reach `cedarc`: the protobuf encoder of cedar-policy, which
`cedarx/src/cedar.rs` uses to pass policies to the Lean compiler, rejects them ("data structure depth
exceeds maximum encodable depth of 90"). This is a limit of the conversion, not of cedarz.

The costs that grow with the number of policies are the `ite` per result slot
built at each merge (O(P²) over a run of P policies) and the linear scans of
the facts list in `norm`.

## 12. Verifying the Rust VM

### 12.1 Shape

- **One generic VM.** Steps, forks, error branches, merging, the run loop, the
  term arena, hashing, the comparisons of nodes, the store and the worklist are
  written once, in `cedarz/kernel/src/{term,reduce,fold,input,vm}.rs`, generic over a
  trait `Index`, in the Rust subset of the cedarx kernel (no closures,
  iterators, slices or `Rc`; `while` loops; `&Vec`). Verus and Charon read the
  same files.
- **`Index`** (`index.rs`) is a multimap from hashes to ids: `find(h)`, the ids
  added with `h` in order (`None` if there are none), and `add(h, id)`. The VM
  hashes a node, or a UID's key bytes, takes the candidates and compares them
  itself, so the index needs no property of the hash, and its spec is about
  data only. The spec `S` is the Verus `ensures` of the two methods and
  `IndexSpec` in `cedarz/verif/CedarzProofs/IndexSpec.lean`, clause by clause.
  The comparisons are not behind the trait: there, Verus would have to prove
  that the hash of a literal agrees with `cell_eq` and does not change when
  the working arena grows, facts about packed values that the Lean relation
  of `cedarx/verif` already states.
- **M** is the VM with `SimpleIndex`, an association list (the first entry of
  a hash wins); **F** is the VM with `FastIndex`, a `HashMap<u64, Vec<u32>>`.
  The key type is `u64`, for which vstd has `obeys_key_model`, so no
  `obeys_key_model` is assumed for a type of the crate.
- **The worklist** is a `Vec` of (pc, states) by decreasing pc: the smallest pc
  is popped from the end, a new state goes after the states of its pc. It is
  `insertByPc`/`partition` of the Lean `loop` exactly, including for backward
  jumps and out-of-range pcs, which the Lean VM allows.
- **Rules of the subset** (Aeneas): a shared borrow of a
  generic container is not held across the join of a `match` or an `if`
  (readers return owned values: `as_lit`, `eq_args`, `rec_node`); an early
  `return` appears only in a loop, and not in a loop inside a `match` arm
  (the loop goes in a function of its own, as `anc_allowed`); the context
  `Ctx` (a struct of borrows) is passed by value, since a loop holding a
  shared borrow of a struct of borrows is not translated; a field and a module do not share a name (the module is `input`). Verus: constants carry `verus_spec`; a `verus_spec` on an inherent
  function without arguments does not expand, so the constructors `empty()`
  have none.

### 12.2 The proofs

- **Verus** (`cedarz/kernel/verus/verify.sh`, which imports the specs of the
  cedarx kernel): both `SimpleIndex` and `FastIndex` meet the trait's spec, and
  every function of the crate is checked for no panic, no overflow and
  termination (every loop and recursive function has a `decreases`);
  `DESIGN.md` §3.6 has the count. The cedarx kernel verifies with the functions made
  `pub` for cedarz.
- **Aeneas** (`cedarz/verif/scripts/extract.sh`): Charon starts from the
  generic `run_sym` and the `SimpleIndex` impl; the translation is
  `cedarz/verif/CedarzKernel/{Types,Funs}.lean`. The trait becomes a structure
  `index.Index I` of two functions, and every function of the VM takes the
  instance as a parameter. The translation calls the cedarx kernel by name;
  the script drops the cedarx types Aeneas re-emits (they come from
  `CedarxKernel.Types` of `cedarx/verif`), binds the cedarx constants as values, and
  checks that every external function is defined by `cedarx/verif` or by
  `CedarzKernel/FunsExternal.lean` (`Vec::pop`, `Option::clone`,
  `PatElem::clone`). Lean typechecks the whole translation against the cedarx
  definitions. The kernel calls cedarx functions whose proofs it reuses:
  `schema::{same_bytes, key_is, key_starts, find_entry}` (byte comparison and
  the search of a type's entry), `decode::push_bytes` and `mem::push_u32`
  (building keys and copying bytes); `key_is`, `key_starts`, `find_entry` and
  `push_bytes` are `pub` for this.
- **Lean** (`cedarz/verif`, sharing the packages of `cedarx/verif`). The
  statements are partial: if a function returns, its result is the one stated;
  that it returns is the Verus side. Aeneas models `Vec::push` as failing past
  `Usize.max` elements, so total specs would not hold for `SimpleIndex`.
  - `IndexSpec` and `simple_spec`: `SimpleIndex` meets `S`.
  - The target theorem, generic over every instance and view meeting `S`: if
    `run_sym` returns leaves, then `runSym` on the related Lean input returns
    the related leaves. With `runSym_sound` (§10), every such instance is
    sound. The relation decodes a term id to its `Term` (`TR`,
    `CedarzProofs/Terms.lean`) and a cell to its canonical erased value
    (`CellO` of `cedarx/verif`).
- **Canonical tables.** The VM compares ids where `runSym` compares terms
  (`norm`, `symEq`, `mergeable`, `mkIte`, the facts of `merge`), so the arena
  must have one id per term. The simulation needs this, not only the
  speed: with two ids for equal terms, `symEq` and `norm` would treat equal terms as different, and the
  leaves would not decode to those of `runSym`. The invariant: every id decodes (`TR`), two
  ids that decode to the same term are equal, and every id is in the bucket of
  its node's hash. `intern` keeps it when the node's hash is the same for any
  two nodes that decode to the same term (for literals, equal values: a set
  hashes its elements with a sum, in any order), and does not change when the
  working arena grows. These two lemmas about `vhash` are on the Lean side.
- **Order of set elements.** The Rust VM walks a packed set in memory order
  (`build_set` keeps first occurrences), the Lean VM a `Set` in sorted order,
  so a term built element by element would differ. `inSetK`
  (`CedarzSpec/Exec/VM.lean`) gives `true` if some element is a known
  ancestor, `false` if all are known not to be, and the operator term
  otherwise, which does not depend on the order (`symIn_ok`).

### 12.3 What is trusted, and the argument that is not mechanized

Trusted: Lean's kernel; Verus and Z3; vstd's specs of `HashMap` (for the key `u64`); Charon
and Aeneas, the Aeneas Lean models of `Vec` and the functions of the two
`FunsExternal` files; Verus and Charon reading the same source. The
conversions and the API outside `cedarz/kernel` (`cedarz/src`) are trusted, as
`MainCrate*` in `cedarx/verif`.

The argument that is not mechanized, in full. The Lean theorem is about every
Lean instance of `Index` satisfying `S`; the Verus theorem is that the Rust
`FastIndex` satisfies `S`. The conclusion, "the Rust VM with `FastIndex`
simulates `runSym`", needs three facts that neither tool checks:

1. The Verus statement of `S` and the Lean one say the same thing. The Lean
   `view i h` is the Verus `bucket(view(i), h)`.
2. The translated generic VM, instantiated with a Lean reading of `FastIndex`,
   computes what the Rust VM with `FastIndex` computes. Aeneas never translates
   `FastIndex`; the step relies on Aeneas translating trait-generic code
   faithfully for every instantiation, and on the generic Rust code being
   parametric: it learns nothing about `I` except through the methods of
   `Index`.
3. That Lean reading exists: the functions of `FastIndex`, read on views, form
   an instance of the Lean structure. This holds because `S` speaks only of
   views, and the Verus proof is about views.

Checks that keep these facts from breaking silently:

- **Parametricity** (fact 2; `cedarz/kernel/scripts/check.sh`). `term.rs`,
  `reduce.rs`, `fold.rs`, `input.rs` and `vm.rs` name no instance of `Index` or map type and
  use no `TypeId`, `Any`, `type_name`, `size_of` or specialization;
  `#![forbid(unsafe_code)]`.
- **The extraction stays generic** (fact 2; `extract.sh`). The translated
  `run_sym` takes the `Index` instance as a parameter, and neither `FastIndex`
  nor `HashMap` appears in the translation.
- **One VM** (fact 2; `check.sh`). The worklist is popped in `run_sym` only,
  and `cedarz/src` calls no step of the VM but `run_sym`.
- **The two statements of `S` agree** (fact 1; `check.sh`). The methods of the
  trait, the fields of the translated structure and the clauses of
  `IndexSpec` are the same names, and each Verus `ensures` names its Lean
  clause.
- **M and F agree on runs** (all three; `tests/differential.rs`). Every run is
  made with both and the leaves are compared id for id.

### 12.4 Lean, the simulation

Done, with no `sorry`. `cd cedarz/verif && lake build` checks it, and
`CedarzProofs/Axioms.lean` and `spec/CedarzSpec/Axioms.lean` fail the build unless
`runSym_sound`, `run_sym_full_sound`, `run_sym_decision_sound` and `schema_side` depend on
`propext`, `Classical.choice` and `Quot.sound` only. The files of
`cedarz/verif/CedarzProofs`, in the order the proof uses them:

1. `Terms`, `Hash`, `NodeEq`: the term relation (`TR`), the hashes of nodes
   and of packed values, and node equality (`node_eq_spec`; `vbytes_eq_spec`
   from cedarx's `same_bytes_spec`).
2. `Intern`: the arena invariant (`Arena`: every id decodes, one id per term,
   every id in the bucket of its node's hash) and `intern_spec`, generic over
   `IndexSpec`.
3. `Reduce`: `mk_not`, `mk_and`, `mk_or`, `mk_ite`, `mk_ands`, `facts_and`
   against the Lean smart constructors.
4. `Input`, `Norm`: the store relation (`PStoreR`) and the reads; the schema
   tables (`SchemaR`, the reads `attr_by_spec`, `tag_by_spec`, `anc_by_spec`,
   and `by_schema_of`, `ty_by_of` for a literal UID and a `uidh`); `norm`.
5. `Mach`, `Steps`: the machine (`MGrows`, `MOk`), the state relation `SR`
   (facts and stack reversed), push, set_slot, branch, raise, `finishOp`.
6. `Fold`, `Ops`: `fold` against `evalOp Map.empty`, and every operator on
   terms (`sym_exists` … `sym_eq`, `sym_op`, `eq_t`) against `symOp`.
7. `Step`: `step_i` against `stepI` by instruction, under `InstrR`, and
   `step` against `step` under `ProgR`.
8. `Merge`: `merge_into` against `merge`, `merge_all` against `mergeAll`.
9. `Run`: the worklist as groups (`WR`, `insertG`), `insert_by_pc` against
   `insertByPc`, `round`, the loop against `loop`, and `run_sym_ok`: if
   `run_sym` returns leaves, `runSym` returns the leaves they decode to.
10. `Bridge`: `ProgR` from the decoded program (`ProgOK` of `cedarx/verif`,
   with `LitKind` and the size bound of `seedLits`), and `run_sym_sound`,
   `run_sym_ok` composed with `runSym_sound`.
11. `Artifact`: the program side from the bytes of the compiled policy set. `artifact_prog`:
    if `decode_policy_set` returns `kps` on the bytes of
    `compilePolicySetEncoded ps schema kind`, the program of `kps` meets the program-side
    hypotheses of `run_sym_sound` (`ProgSide`: `ProgOK`, `LitKind`, the arena
    fits in a `u32` offset, at most `(usize::MAX - 16) / 4` instructions).
    The last two come from the encoder, which writes both sizes as `u32`.
    `run_sym_full_sound` takes the bytes of a `.full` compiled policy set and
    `run_sym_decision_sound` those of a `.decision` compiled policy set.
    `run_sym_full_sound` and `run_sym_decision_sound` compose this with
    `run_sym_sound` and with the cedarx theorems on the program machine
    (`FullPath.codeOf_exec`, `DecisionPath.codeOf_exec`, `IR.assemble_correct`, as in
    `end_to_end`): for a concrete input that conforms to the schema
    ([`DESIGN.md` Definition 9](DESIGN.md#def-conform)), is canonical
    ([Definition 10](DESIGN.md#def-canonical)) and is consistent with the partial
    input, some leaf holds and every leaf whose guard holds evaluates to
    `.done (ps.map (IR.stat ·.toExpr req es)).toArray` for the full program run with
    `ids.len()` slots, and to `.done #[if (isAuthorized req es ps).decision = .allow then 1 else 0]`
    for the decision program run with one slot. The input is stated
    as `InputR`, `CtxR` without the program.

How the proof handles a full arena. Once the term arena is full, `intern`
returns `FALSE`, and the VM goes on running on ids that do not mean the
terms of `runSym`; `run_sym` returns no leaves (`leaves = none`). Every spec
therefore takes arguments that decode to arbitrary terms, and concludes that
its result decodes, to the Lean result when the final machine is neither full
nor out of working memory (`Dec`, `MOk`). The final theorem assumes
`leaves = some`, so every machine of the run is `MOk`, and every decoded
value is the Lean one.

Hypotheses of `run_sym_sound` beyond those of `runSym_sound`: the arena given
to `run_sym` meets the invariant and holds `true` and `false` at ids 0 and 1;
the Rust store and request decode to the Lean partial input (`CtxR`); the
literal segment of the memory is the program's; and the program has at most
`(usize::MAX - 16) / 4` instructions, so that the Rust fuel is the Lean fuel.
The program-side facts (`ProgOK`, `LitKind`, `hfits`) are hypotheses of
`run_sym_sound`; `Artifact` proves them, and the instruction bound, for the
programs of a compiled policy set. §12.5 lists what is left uncovered.

Two details of the kernel are there for the proof:

- `fold.rs`, `ip_range`: `Fault` on fewer than 2 operands, as `isInRange` is
  a `typeError` there in Lean.
- `vm.rs`, `insert_by_pc`: a group at the end of the worklist is pushed, not
  inserted at index `len`. Rust's `Vec::insert` accepts `len`; the Aeneas
  model fails on it, so with `insert` the translated `run_sym` fails on every
  run that inserts at the end, and a partial theorem says nothing about them.

The second points to a gap in what is trusted (§12.3): a model of Aeneas that
fails where Rust succeeds does not make the theorem false, it makes it vacuous
on those runs. Nothing checks this mechanically.

### 12.5 What the theorems cover, and what they do not

The top-level theorems are `run_sym_full_sound` and `run_sym_decision_sound`
(`Artifact`, §12.4). They start from the bytes `compilePolicySetEncoded ps schema kind md`
writes (`.full` and `.decision`) and the program `decode_policy_set` returns on
them, and end at
Cedar: on a concrete input that conforms to the schema, is canonical and is
consistent with the partial input, some leaf's guard
holds, and every leaf whose guard holds evaluates to the status of each
policy (full program) or to `isAuthorized`'s decision (decision program).
The program side (`ProgOK`, `LitKind`, the arena and instruction bounds) is
proved, not assumed. `run_sym_sound` (`Bridge`) is the same statement for any
assembled program that meets the program-side hypotheses and any concrete input, with the outcome of
`prun`.

They are not end to end. Apart from the paper argument of §12.3, these are the gaps.

1. **The input is assumed, not built.** `InputR` (the Rust store and request
   decode to the Lean partial input; `CtxR` in `run_sym_sound`) and
   `ArenaOK` of the arena passed to `run_sym` are hypotheses. The code that
   builds them, `PInput::concrete`, `hole`, `orec` and the store tables in
   `cedarz/src/input.rs`, is outside the kernel, so it is neither translated
   nor verified. A bug there breaks soundness without breaking any proof.
   The compiled schema's tables are the exception: `PInput::set_schema`
   (after comparing the schema ids of the `.cesc` and the compiled policy set, a check that is tested and not proved)
   decodes them with the cedarx kernel's `decode_schema`, and `schema_side`
   (`CedarzProofs/Artifact.lean`) proves that the decoded tables are related
   to the Lean ones (`SchemaR`, part of `InputR`) and that a concrete store
   the kernel's `check_entities` accepts meets `StoreOK.schema`.
2. **A model of Aeneas can make the theorems vacuous.** The statements are
   partial: if the translated `run_sym` returns, then the result is related.
   A Lean model that fails where Rust succeeds turns runs into failures, about
   which the theorems say nothing (an example is `Vec::insert` at the end of a vector, §12.4). Fact 2 of
   §12.3 assumes this away, and nothing checks it mechanically.
3. **The leaves are not read by verified code.** The conclusion relates the
   Rust leaves to the Lean leaves through `LeafR`. `leaf_decision`,
   `run_decision` and the evaluator in `cedarz/src` (`eval.rs`, `holding`)
   interpret them unverified.
4. **The full program stops at the policy statuses.** Its leaves evaluate to
   `IR.stat` of each policy (Cedar's `evaluate` on the policy: 1, 0 or an
   error code), not to the determining and erroring policies of
   `isAuthorized`. cedarx goes from statuses to those lists in the Rust
   `authz.is_authorized` (`is_authorized_correct`); cedarz does not call it on
   leaves.
5. **Main-crate arguments.** As in `end_to_end`, some facts about
   `cedarz/src/lib.rs` are choices of the arguments in the statement, not
   checked: `PolicySet::full` and `PolicySet::decide` (on a `PolicySet<kind::FullProgram>`
   and a `PolicySet<kind::DecisionProgram>`, whose `from_bytes` checks the kind byte)
   call `PolicySet::run`, which passes the program `decode_policy_set` returned, with `ids.len()` and 1
   result slots, and a
   memory whose literal segment is the program's (`Segs::new`).
6. **Side conditions.** The compiled policy set theorems assume a 64-bit platform (`hplat`) and a concrete input
   that conforms to the schema and is canonical, the hypotheses of the compiler correctness theorem. They
   have no hypothesis `es.Transitive` ([`DESIGN.md` Definition 11](DESIGN.md#def-closed)), which the
   cedarx end-to-end theorems take: the VM reads ancestors as the partial store lists them (`EntOK.anc`,
   `ancClosed`) and as `es` stores them. The bound of `(usize::MAX - 16) / 4` instructions is proved for
   the programs of a compiled policy set (the encoder writes the count as a `u32`); it
   stays a hypothesis of `run_sym_sound` for programs from elsewhere.

The VM keeps terms in the tables of the partial store (§2.1); it has one append-only working arena per
run, whose overflow ends the run with a failure; it runs on Lean's fuel; it has no budget, interrupt,
rules beyond the boolean ones or leaf merging.

## 13. Decisions and limits of the reducer

- **Partial input.** A store and a request whose values may be unknown, as
  close to the concrete ones as possible (§2.1). The converter from TPE's
  partial inputs is `cedarz::tpe` (§15).
- **No schema rules** in the reducer (§6). The boolean rules apply only to
  terms whose sort is boolean without a schema (`Term.isBool`); a hole such as
  `?{context.mfa}` is not one, so `?{context.mfa} || ?{context.mfa} == false`
  stays (catalog case `context-mfa`). Schema facts enter through the store
  instead: the compiled schema's tables answer entity reads (§2.1).
- **Reducer.** Stage 1 and the boolean rules of §6, each a bounded local
  rewrite (`spine = 16`), proved in Lean (`valBool_mkAnd`, `valBool_mkOr`,
  `eval_mkNot`, `eval_mkIte_true/false` in `Thm/Reduce.lean`) and, for the Rust
  kernel, by the simulation (`mk_and_spec`, `mk_or_spec`, … in
  `CedarzProofs/Reduce.lean`). On the catalog (`cedarz/catalog`, 39 cases,
  each with the compiled schema's tables), the full program's single guard is
  `true` in 30.
- **Sets in the input.** Concrete or a hole (§2.1).
- **Leaves are not merged.** Leaves with the same outcome stay separate: a
  leaf costs no further steps, its guard is shared in the term DAG, and
  "decided" (every leaf has the same outcome) does not change. The output
  pass builds one guard per outcome when it needs one.

Limits of the reducer:

- **Unsatisfiable leaves.** A leaf whose guard is unsatisfiable but not `false` makes a run look
  undecided.
- **Disjunction chains.** 9 catalog cases end with a full guard that is not `true`.
  `context-mfa` and `context-mfa-and-level` need the sort of a hole (a typed reducer). In the other 7 the
  guard is an `||` chain whose resolvents are not adjacent. In `unlisted-principal`, `principal-eid` and
  `principal-unknown` the merge builds `x || (y || z)`, and resolution would have to compare `x` with each
  disjunct of the chain; in `datetime-now` and `device-and-level` a conjunction inside a chain has its
  conjuncts negated by other disjuncts of the chain. Resolving them needs a pass over a whole `||`
  chain.
- **Record equality.** The reducer does not rewrite `{k₁: a₁, …} == {k₁: b₁, …}` to `a₁ == b₁ && …`. The
  rewrite is sound only for records with distinct keys, which the Rust kernel would check with a nested
  loop, and it makes `==` on terms recursive through `eqcell`, with no termination measure that Verus can
  check on the arena.

## 14. Where TPE's inputs are more expressive

TPE's inputs all convert exactly (§15.1). What cedarz cannot state comes
from the knowledge extension of #2581 and from what TPE takes from the schema
for an entity whose UID is unknown.

1. **Schema facts about an entity whose UID is unknown.** For the facts
   about the entity itself, the store carries the compiled schema's tables,
   and the VM answers `in`, `has`, `hasTag` and the reads of a required or
   undeclared attribute from them, for a `uidh`, an entity the open store
   does not list, and an open table (§2.1). On the comparison program of
   §15.3 the tables decide 44 more inputs, among them the 35 that TPE decides
   and cedarz without the tables does not (`bank_transfers` with the
   principal unknown). What is left:
   - the types of what a read returns: `principal.manager` is a `User`, but
     the read is a term, not a `uidh`, so a read of it is a generic term
     again. This needs sorts on terms (a typed reducer, §13), which the
     tables give for every attribute and context field (their nodes);
   - `in` on a set literal for a `uidh` (`principal in [G1, G2]`), which
     stays a term even when no element has an allowed type;
   - the eids of an enum type (`Eids.oneOf`), and the principal and resource
     types each action allows (`ActionEntry`), which would tell an unknown
     action's branch which types its principal can have.

2. **An absent entity attribute or tag next to siblings of unknown
   presence.** #2581 can mark an attribute or tag `"absent"` while other
   optional ones may or may not be there. An entity table cannot be an
   `ite` of tables, because a listed entry holds whenever the entity exists
   (`EntOK.attrs`), so `tests/catalog.rs` leaves the table open and the
   absent entry unknown: sound, but the absence is lost.
3. **Records with more than `iteDepth` fields of unknown presence.** For a
   record value the same knowledge is exact as an `ite` of records
   (`PInput::maybe_record`, §2.1), but the VM reads through at most
   `iteDepth` = 8 levels, past which `has` is a generic term and the absence
   is lost again, and the tree has 2ⁿ leaves. An open record with an absent
   set would be exact in linear size, but it changes the record reads of the
   VM, not only the input.

`from_tpe` reads cedar-policy 4.16, which does not include #2581, so its `PartialEntities` has no
`knowledge` key; only the catalog reader takes #2581's format.

Entities that do not exist: TPE cannot say it; cedarz has `EX_NO`, and both readers take an explicit
list (`absent_entities` in the catalog, the `absent` argument of `from_tpe`).

## 15. Comparison with TPE

Cedar's type-aware partial evaluation (TPE, `PolicySet::tpe` in cedar-policy
4.16, code in `cedar-policy-core/src/tpe/`) and cedarz both take a request and
a store some of whose parts are unknown, and both end with something to
finish once the unknowns are known. This section compares what each can leave
unknown, what each returns, and how often each decides without the concrete
input. The files are `cedarz/src/tpe.rs` (`cedarz::tpe`, feature `cedar`: the
conversion and the finish step) and `cedarz/examples/tpe.rs` (the comparison
program of §15.3).

### 15.1 What TPE takes, and the conversion

A TPE input is a `PartialRequest` and `PartialEntities`. The principal and the
resource have a known type and an optional eid; the action is known; the
context is known in full or unknown. Each listed entity has a known UID, and
its attributes, ancestors and tags are each known in full or unknown, with
concrete values. An unlisted entity is unknown, its existence included. A
concrete input agrees with a TPE input when the known parts are equal
(`check_consistency` in `tpe/entities.rs` and `tpe/request.rs`). TPE reads the
unknowns with the schema: it typechecks each policy in the one request
environment the principal type, action and resource type select, and answers
`has` with `false` for an attribute the type cannot have.

`cedarz::tpe::from_tpe` maps each part to the partial store and request of
§2.1:

| TPE | cedarz |
|---|---|
| known UID, action, context, attribute or tag value | literal |
| principal or resource, eid unknown | `uidh` of the type |
| context unknown | the record of the context type's required fields, each unknown |
| attributes unknown | the same for the entity type's attributes |
| tags unknown | an empty open table; closed if the type has no tags |
| ancestors unknown | an empty open table; closed if no type can be an ancestor |
| listed entity | `exists`, the known tables closed |
| unlisted entity | the store's open flag |
| entity in `absent` (an extension) | `EX_NO`, every table empty and closed |

An unknown record is open (`orec`) if its type has an optional field and
closed (`rec_of`) otherwise. An unlisted entity that the input mentions (the
principal, the resource, a UID in a known value or among known ancestors) is
added with its existence unknown and its parts read with the schema, so that
`in` on it is answered from the schema's hierarchy as TPE answers it. Each hole
is recorded with where its value is (`At`); `FromTpe::instance` reads it to
give the holes their values, and the pretty-printer names them by it. Reading
the unknowns with the schema is sound because cedarz's theorems assume the
concrete input conforms to the schema ([`DESIGN.md` Definition 9](DESIGN.md#def-conform), §4).

TPE is strictly less expressive than cedarz as an input language. Every TPE
input converts, so `from_tpe` fails only on the packing limits of
`cedarx_kernel::pack_value` (a segment over 2³⁰ bytes, nesting over 256), and
the concrete inputs that conform to the schema and agree with the converted input
are those that agree with the TPE input. This follows from the code on
both sides and is exercised by the comparison program, whose finish step (which also checks
agreement) succeeds on every concrete input; there is no mechanized proof.
cedarz can also leave unknown the action, the type of the principal or the
resource (a `hole`), one field of the context or of an entity's attributes or
tags with the others known (`orec`, an open table with entries), a value
inside a known one, whether a listed entity exists (`EX_UNKNOWN`) or that it
does not (`EX_NO`), that the unlisted entities do not exist (a closed store),
and some ancestors with others known.

The knowledge extension of cedar-policy/cedar#2581 (not in 4.16) adds a
`knowledge` key to TPE's JSON: per field of the context or of an entity's
attributes or tags, `present`, `absent`, or a refining object.
`cedarz/catalog/README.md` gives the format and `tests/catalog.rs` reads it.
All of it maps to cedarz's records and tables except a field known `absent`
next to an optional field of unknown presence. For a record value the input
states it exactly as an `ite` of records (`PInput::maybe_record`), which the VM
reads through (`recTree`, `hasTree`, `attrTree`, §2.1; catalog cases
`attr-record-absent`, `attr-record-maybe`), at 2ⁿ records for n fields of
unknown presence. For an entity's attribute or tag table it is not available,
since a listed entry is present whenever the entity exists (`EntOK.attrs`), so
`tests/catalog.rs` leaves the table open and the absent field unknown (case
`attr-absent-open`): sound, and the absence is lost. §14 items 2 and 3 are
these two gaps.

TPE's entity JSON is Cedar's, except that a missing `attrs`, `tags` or
`parents` means unknown, not empty (`EntityJson`, `tpe/entities.rs`).
`Entities::to_json_value` omits empty tags, so feeding Cedar's output to
`PartialEntities::from_json_value` makes those tags unknown;
`examples/tpe.rs` writes all three keys out (`tpe_json`). Action entities must
be removed, since TPE rejects them (`UnexpectedActionError`) and adds the
schema's own.

### 15.2 What each returns, and when each decides

TPE returns, per policy, a residual: `true`, `false`, an error, or a Cedar
expression over the unknowns, and a decision when the residuals settle it.
`decide` (`tpe/response.rs`) settles it from four facts only: some forbid is
`true` (deny); no permit is `true` or residual (deny); no forbid is `true` or
residual and some permit is `true` (allow). Residuals are Cedar policies: they
print, convert to a PST, and `reauthorize` takes them. TPE's residuals are
linear in the size of the policies.

cedarz returns leaves, each a guard and an outcome over the holes (§8). The run
decided the request when every leaf has the same outcome. A guard is not a
Cedar expression (`cedarz/catalog/README.md`, "Reading the output"): a read that
would raise is `false` in it, `&&` does not short-circuit, and errors are
explicit (`raises(e, Err)`). There is no translation of leaves to Cedar. The
leaves are paths, so their number can grow with the number of independent
unknown branch points, merging at policy boundaries notwithstanding (§7).

Three causes separate the inputs one side decides and the other does not:

1. **A policy that can only be false or an error.** TPE keeps `e && false` as
   a residual when `e` may error (`can_error_assuming_well_formed` in
   `tpe/evaluator.rs`), since the policy is then an error rather than `false`.
   Either way the policy does not count for the decision, but `decide` counts
   it as a residual and does not decide. cedarz forks on the error, and on no
   path is the policy `true`.
2. **Path sensitivity.** cedarz carries the guard's facts down a path, so
   `context.mfa` on one path and `!context.mfa` on the other are both
   settled. TPE evaluates each policy on its own.
3. **Types of an unknown principal.** With the principal's eid unknown, TPE
   typechecks in the environment of its type, where for example `principal in
   Bank::Role::"teller"` is `false` by the schema's hierarchy. cedarz answers
   such an `in` from the compiled schema's tables in the store (§2.1); without
   them the `in` stays a term.

To finish, TPE's `reauthorize` validates the concrete request and entities
against the schema, checks that they agree with the partial input, and runs
Cedar's authorizer on the residuals. cedarz's `FromTpe::instance` checks
agreement, packs the concrete store into a copy of the partial input's
segment and gives each hole its value; `Instance::decision` evaluates guards
until one holds. It does not validate the concrete input against the schema:
cedarz assumes that it conforms, as the unchecked path of cedarx does; the checked path of cedarx runs
`check_request` and `check_entities` ([`DESIGN.md` Definition 12](DESIGN.md#def-checked), §4).

### 15.3 The comparison program

`cargo run --release --features cedar --example tpe` (in `cedarz/`) runs, for
each fixture of the cedarz differential test and `large_hierarchy` (6223
entities, 100 policies), requests generated as in `cedarx-integration/src/fixture.rs`, at
most 100 taken at an even stride. Each request gives five TPE inputs:
`resource?` (the resource's eid unknown), `principal?` (the principal's eid
unknown), `context?` (the context unknown), `attrs?` (the principal's and the
resource's attributes and tags unknown, their ancestors known) and `nostore`
(no entity listed). TPE runs `PolicySet::tpe`; cedarz runs the decision and the
full program on `from_tpe`'s input, with the tables of the compiled schema in
its store (`CEDARZ_SCHEMA=0` leaves them out). Then each finishes on the
concrete input, and both decisions, and the decisions either reached without
the concrete input, are compared with `Authorizer::is_authorized`. The program
also prints the times of each step.

The numbers below are of a run on 13 fixtures (1220 requests, 6100 TPE inputs)
with `CEDARZ_FIXTURES` set to every fixture but `tax_preparer`: its policies
have templates, which cedarz rejects (`PolicySetLoadError::Templates`), and the program
does not skip it. Decided without the concrete input, totals over the 13
fixtures:

| input | TPE | cedarz, no schema tables | cedarz | TPE only | cedarz only |
|---|---|---|---|---|---|
| `resource?` | 333 | 405 | 405 | 0 | 72 |
| `principal?` | 355 | 436 | 473 | 0 | 118 |
| `context?` | 843 | 815 | 822 | 34 | 13 |
| `attrs?` | 283 | 348 | 348 | 0 | 65 |
| `nostore` | 155 | 220 | 220 | 0 | 65 |
| all | 1969 | 2224 | 2268 | 34 | 333 |

"TPE only" and "cedarz only" are against cedarz with the tables. The rows that
change with the tables are `bank_transfers` with the principal unknown (39 to
76; without the tables TPE decides 35 that cedarz does not, by cause 3),
`sales_orgs` with the context unknown (22 to 28) and `hotel_chains` with the
context unknown (52 to 53). The requests only cedarz decides are of cause 1
in the requests inspected: every residual permit, or every residual
forbid, has a literal `false` conjunct in TPE's output (a check on the printed
residuals, not a proof). The 34 that only TPE decides are all `verified_access` with the context
unknown, where cedarz decides none of the 100 (about 10 leaves per run). Wrong decisions, on either side, with or without the
concrete input, with or without the tables: 0.

### 15.4 Differences in use

- **Setup.** TPE needs the policies and the schema. cedarz needs the
  compiled policy sets of `cedarc`, compiled once per schema and policy set, and policies
  of 45 or more conjuncts do not reach `cedarc` (§11).
- **Input.** TPE's input is validated on construction. cedarz's input built
  directly (`PInput`) is not checked, and the theorems assume that the concrete inputs conform to the schema;
  through `from_tpe`, cedarz gets TPE's validation of the partial input.
- **Output.** TPE's residuals are Cedar and go wherever Cedar policies go:
  printed, stored, re-evaluated, translated to a database query. cedarz's
  leaves are read by cedarz: `cedarz::pretty` prints Cedar-like text, and
  `cedarz::eval` evaluates them on a concrete input. A leaf's guard is a
  precondition that can be tested without running anything else, which TPE
  has no counterpart for.
- **Errors.** In TPE an error is a residual `error()` or a policy whose
  residual may raise, and which error is not visible. cedarz's guards name the
  error and the expression that raises it, and the full program gives each
  policy's error status per leaf.
- **Assurance.** cedarz's kernel is verified against the Lean VM `runSym`,
  whose soundness is proved (§12, with the limits of §12.5). TPE's Lean model
  has soundness theorems (`Cedar/Thm/TPE.lean`) under `isValidAndConsistent`;
  the Rust TPE is differentially tested against it, not proved.
