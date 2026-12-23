# The cedarz example catalog

`tests/catalog.rs` runs the cases of `cases.json` on `policies.cedar` and
`schema.cedarschema`, and writes the leaves of the decision and the full
program, as Cedar-like text, to `expected.txt`. The test fails if the report
changes; `CEDARZ_BLESS=1 cargo test --release --features cedar --test catalog`
rewrites it.

## Files

- `schema.cedarschema`, `policies.cedar`: one schema and one policy set. Each
  policy has an `@id`, which names its result slot in the full program; the
  comment above it lists what it exercises.
- `entities.json`: the concrete store, in Cedar's entity JSON format.
- `cases.json`: the cases. A case has a `name`, an `about`, a partial
  `request`, partial `entities`, and an `instance`.

## The partial input

A case's partial input is its `request` and the entities of `entities.json`,
where those of the case's `entities` replace the concrete ones with the same
UID, and the store carries the tables of the compiled schema that `cedarc
--schema` writes for `schema.cedarschema` (`entities.json` passes it). The
VM reads from them what holds of every entity of a type where the store
does not say (`../../docs/symbolic-vm-design.md` §2.1). The format is that of
Cedar's type-aware partial evaluation (TPE), with
the `knowledge` key of cedar-policy/cedar#2581 (not in cedar-policy 4.16), and
a few extensions for what cedarz can leave unknown and TPE cannot. A file that
uses no extension means what it means to TPE.

### Request (#2581)

```json
{
  "principal_type": "User", "principal_eid": "bob",
  "action": "Action::\"delete\"",
  "resource_type": "Doc", "resource_eid": "d1",
  "context": { "tries": 0, "labels": [] },
  "knowledge": { "context": { "mfa": "present", "device": { "version": "present" } } }
}
```

- Without `principal_eid` (`resource_eid`), the principal (resource) has the
  type and an unknown eid.
- Without `context` and `knowledge.context`, the context is unknown.
- A context field is known if `context` gives its value. In `knowledge`,
  `"present"` is "there, with an unknown value", `"absent"` is "not there",
  and an object refines a record value field by field.
- A field neither gives is, by the schema: present with an unknown value if
  required, unknown (there or not) if optional.

### Entity (#2581)

```json
{
  "uid": { "type": "User", "id": "alice" },
  "attrs": { "name": "alice", "address": { "city": "Paris" } },
  "parents": [{ "type": "Group", "id": "staff" }],
  "tags": { "project": "public" },
  "knowledge": { "attrs": { "age": "present", "manager": "absent", "address": {} } }
}
```

- `attrs` and `knowledge.attrs` as the context: a value, `"present"`,
  `"absent"`, or a refining object. An attribute neither gives is, by the
  schema, present with an unknown value if required, unknown if optional. An
  empty refining object (`"address": {}` above) keeps the known fields of the
  value and leaves the optional ones it does not give unknown.
- `tags` and `knowledge.tags` likewise; a tag neither gives is unknown.
- Without `attrs` and `knowledge.attrs`, the attributes are unknown; likewise
  `tags`.
- `parents` are the direct parents, all of them; without `parents`, the
  ancestors are unknown.
- A listed entity exists. An entity that is not listed is unknown.

Values are Cedar's entity JSON: an entity as `{"type", "id"}` or
`{"__entity": …}`, an extension value as `{"fn", "arg"}` or `{"__extn": …}`.
The implicit forms need the type from the schema, so a context whose action is
unknown (below) uses the explicit ones.

### Extensions

- **Unknown request variables.** Without `principal_type` (`resource_type`),
  the principal (resource) is unknown, its type too; without `action`, the
  action is unknown, and the context's type with it.
- **Entity existence.** `"knowledge": {"entity": "unknown"}`: whether the
  listed entity exists is unknown.
- **Absent entities.** `"absent_entities": [uid, …]` in a case: these
  entities do not exist, whatever `unlisted_entities` says. An entity both
  in `entities` and in `absent_entities` is an error. `cedarz::tpe::from_tpe`
  takes the same list as its `absent` argument.
- **Unstated parts.** `"knowledge": {"unstated": {"tags": "absent"}}`: the tags
  not given are absent, not unknown; likewise `"attrs": "absent"` for the
  optional attributes not given. `"unstated": {"parents": "unknown"}`: the
  entity may have parents besides those listed.
- **Unlisted entities.** `"unlisted_entities": "absent"` at the top of
  `cases.json` (or in a case): an entity that is not listed does not exist.
  The default, as in TPE, is `"unknown"`. `cases.json` sets `"absent"`, so
  that the entities of `entities.json` are the whole store.
- **Field states.** `"unknown"` as a state in `knowledge`: whether the field is
  there is unknown, as for an unstated optional field.

A field known `absent` while other fields of the same record may or may not
be there is stated exactly for a record value (the context, or a
record-valued attribute): the record is the `ite`, on one boolean unknown
per field whose presence is unknown, of the records with and without each
of them (`PInput::maybe_record`), and the VM reads `has` and attributes
through it. Printed, the unknown is `?{P has f}`. An entity's attribute or
tag table cannot be an `ite`, so there the table is open and the absent
field is read as unknown, which is sound and loses that it is absent; the
same happens when more than `cedarz::ITE_DEPTH` (8) fields have an unknown
presence, or for tags whose unstated keys are unknown.

## The concrete input

Each case is checked on one concrete input: the entities of `entities.json`,
and the case's request with the values of its unknowns given by `instance`:
`"principal"`, `"action"`, `"resource"`, `"context"` (the whole context), or
`"context.f.g"` for a field (`null` for an absent optional field). The test
rejects a partial input that is not consistent with the concrete one. On the
concrete input, some leaf of each program must hold, and every leaf that holds
must give cedarx's results.

## Reading the output

Guards and slot values are terms of the cedarz term language (`Term.eval` in
`../../spec/CedarzSpec/Exec/Term.lean`), printed in a Cedar-like syntax. They are not
Cedar expressions, and they are read differently:

- A term never raises. An operator application whose evaluation would raise
  evaluates to `false`. `&&`, `||` and `!` are boolean operations on the values
  of both operands, with no short-circuit, so the order of conjuncts does not
  matter, and the reducer reorders them. `Doc::"d1" has price &&
  exists(Doc::"d1")` and `exists(Doc::"d1") && Doc::"d1" has price` are the
  same guard.
- Errors are explicit. Before an operation that may raise, the VM forks on its
  error conditions, written `raises(e, Err)` ("evaluating `e` raises `Err`"):
  one successor raises `Err`, as cedarx does (to the policy's handler, which
  records the error as the policy's status in the full program), and the
  other continues with the condition false in its facts. So a read such as
  `Doc::"d1".price` occurs only in guards and slots that also require the read
  not to raise, e.g. `exists(Doc::"d1") && Doc::"d1" has price`; where that
  does not hold, the value the read takes in the term does not matter.
- Faults are dropped. A step that is a type error in cedarx (an operand with
  the wrong tag for its opcode) cannot happen on an input that is valid for the
  schema, so a state that would fault is dropped and has no leaf. The leaves
  cover the paths without a fault; the soundness theorem (`runSym_sound`)
  assumes that the concrete run does not fault, which the cedarx proofs show
  for valid inputs.
- In the full program, a status is `if c then true else false` and not `c`:
  statuses are integers in the VM (1, 0, or an error code), not booleans.
