# Running several compiled policy sets on one request: `MultiPolicySet`

A large policy set (say 10⁶ policies) can be split into parts, each indexed by the principals or
resources its policies apply to. At request time only the parts that can apply are fetched. With
cedar-policy this works by concatenating the policy texts of the fetched parts. With cedarx each
part is compiled on its own, to its own compiled policy set.

<a id="def-part"></a>
**Definition 1 (Part).** A *part* is one compiled policy set of a `MultiPolicySet`: the compiled policy set `cedarc`
writes for one list of policies, loaded as a `PolicySet` (`PartFrom schema` in the proofs, with or without
templates). The parts of a `MultiPolicySet` are compiled for one schema and hold full programs
(`cedarc --full`); a `MultiPolicySet` of decision programs does not exist (§1 says why).

`MultiPolicySet` runs the programs of several parts on one request, sharing everything that does not
depend on the program, and returns Cedar's response on their union.

The goal, for disjoint policy lists `p₁ … pₖ` compiled against the same schema `s`, and a request and
entities that conform to `s` ([`DESIGN.md` Definition 9](DESIGN.md#def-conform)), are canonical
([Definition 10](DESIGN.md#def-canonical)) and are closed ([Definition 11](DESIGN.md#def-closed)):

```
MultiPolicySet [compile p₁, …, compile pₖ]  =  isAuthorized (p₁ ++ … ++ pₖ)
```

where `isAuthorized` is Cedar's (`Cedar/Spec/Authorizer.lean`) and equality is up to the
representation of policies (indices into the policy tables in cedarx, `PolicyID`s in Cedar). The index
that picks the parts is outside this document. Its condition is that a policy of a part that is not
fetched contributes nothing to the response, neither a satisfied policy nor an error. Its principal or
resource scope being false on the request is enough, since Cedar evaluates the scopes before the
conditions and `&&` stops there. For `principal in u`, this means fetching by the principal and its
ancestors.

## 1. Why the union decomposes

Cedar's `isAuthorized` computes three sets with filters over the policy list: `satisfiedPolicies
.forbid`, `satisfiedPolicies .permit` and `errorPolicies`, then decides allow iff the forbids are empty
and the permits are not. Each set of `p₁ ++ p₂` is the union of the sets of `p₁` and `p₂`, since a
policy's evaluation reads only the request and the entities, not the other policies. So the response on
the union is the combination of the responses on the parts:

- determining policies and erroring policies: the union of the parts' sets;
- decision: allow iff some part has a satisfied permit and no part has a satisfied forbid.

The combination needs each part's satisfied permits and satisfied forbids separately. A part's decision
alone is not enough: a part's `deny` may mean "a forbid holds" (the union denies) or "no permit holds"
(the union may still allow). So `MultiPolicySet` takes full programs only.

The Lean statements are in `spec/CedarcSpec/Thm/Union.lean`: `satisfiedPolicies_append`,
`errorPolicies_append`, their `_flatten` forms over a list of policy lists, `isAuthorized_flatten`
(Cedar's response on `pss.flatten` is the combination of the parts' `satisfiedPolicies` and
`errorPolicies`, with `unionAll`) and `isAuthorized_flatten_decision` (allow iff no part has a
satisfied forbid and some part has a satisfied permit).

## 2. The kernel and its proofs

- `cedarx/kernel/src/authz.rs`: the trait `Parts` (`count`, `part`) and `is_authorized_many`, which runs
  the existing `is_authorized` on each program into three scratch vectors, then appends their entries,
  offset by the number of policies before them, to the output vectors (`run_part`, `push_off`,
  `push_off_err`). Each satisfied or erroring index is copied once more than if each program appended
  into one buffer directly, and in exchange the proof of each part is the existing result for
  `is_authorized`. Verus checks the absence of panics and overflows and the termination of the loops
  (`decreases`). A total of `2^32` policies or more is a `Fault`.
- `cedarx/verif/CedarxProofs/Many.lean`: `is_authorized_many_run`, from the per-program `Authz.RunPost`
  of each part to `RunPost` of the concatenation.
- `cedarx/verif/CedarxProofs/CorrectOnBytesMany.lean`: `end_to_end_many` (from the bytes `cedarc`
  wrote for each part, by either load path, with or without templates, to Cedar's
  `isAuthorized req es pss.flatten`, in order, or `OutOfMemory`), `end_to_end_many_union` (the same
  stated through `isAuthorized_flatten`, as the union of the parts' responses) and
  `end_to_end_many_checked` (with the kernel's schema checks in place of conformance, as
  `end_to_end_checked`). Besides the hypotheses of `end_to_end` (conformance or the checks,
  canonical inputs (proved in the `_packed` theorem), `es.Transitive`, and the main-crate hypotheses
  `MainCrateRequest`, `MainCrateStore`, `LoadProg`, `LoadLinks`, `LoadIndex` for each part), they
  take one `schema` for every part (`PartFrom schema`) and fewer than `2^32` policies in all
  (`htot`). They have no hypothesis that the ids are distinct: Cedar's `isAuthorized` on a list of
  policies does not read the ids. The translation adds no trusted Aeneas model, and the axiom guards
  of `spec/CedarcSpec/Axioms.lean` and `cedarx/verif/CedarxProofs/Axioms.lean` cover the theorems.

## 3. The API (`cedarx/src/multi.rs`)

- `MultiPolicySet` borrows several checked `PolicySet`s (`new(&[&PolicySet])`) and runs them as one set
  whose policies are theirs, in list order. `MultiSession` is its session. Each checked set carries its
  compiled schema, so `new` checks that the sets' schema ids are all equal and borrows the first set's
  compiled schema for the request and store checks, cloning nothing.
- `UncheckedMultiPolicySet` and `UncheckedMultiSession` (behind `internals`) borrow unchecked sets and do
  not check requests or stores.
- `new` fails with a `LoadError` if a set has no schema id, if two schema ids differ, if a policy id
  (static or link) is in two sets, if the sets have `2^32` policies or more, or if the list is empty
  (`UncheckedMultiPolicySet::new` accepts the empty list and denies). The union of Cedar policy sets is
  a policy set only if its ids are distinct, which is why the API rejects duplicates although the
  theorems do not need it.
- `is_authorized` and `is_authorized_into` return the existing `Response`, whose policies are global
  indices into the concatenation of the sets' policy tables, in list order. `policy(i)` gives the
  `PolicyInfo` of global index `i`, and `locate(i)` the pair (set, index in the set).
- What is shared across the programs of one request: the packed request (packed once, and checked once
  against the compiled schema in the checked API), the store, one `Vm` (its working arena, stack and
  result buffers are reset by each run), the table of hinted entity lookups of the `Vm`
  ([`BYTECODE_DESIGN.md`](BYTECODE_DESIGN.md) §6.9; it records positions in the store, which are the same for every program),
  and one response buffer. Not shared: each program's own dispatch (`jmpact`, `jmpuid`), literals and
  result slots. The cost per program on top of the work it does is one entry into the kernel and one
  dispatch on the action; `cedarx-integration/examples/multi_cost.rs` measures it. A split of the same policies costs
  more per program than the fixed cost alone, since an attribute read or a scope test common to policies
  of two parts is done in each.
- A forbid found in one program fixes the decision at deny, but the full response still needs every
  program's forbids and errors, so the runner runs them all.
- Decision programs are not supported: combining them needs a three-way result from each part (`decideP`
  and `decision_correct` would change), so `MultiPolicySet` takes full programs only.

## 4. What is not proved

The `impl Parts for MultiPolicySet` (that it returns each set's program, links, index of the links and
effect bytes, stated in the docstring of `end_to_end_many`), the conversion of the kernel's global
indices into a `Response` and `policy(i)`/`locate(i)`, and the checks of `UncheckedMultiPolicySet::new`
and `MultiPolicySet::new` are tested by `cedarx-integration/tests/multi.rs` and not proved. That equal schema ids
mean one schema is assumed, as for `PolicySet`: they are hashes `cedarc` writes. The tests are
hand-written splits, the rejections, and `split_cases`, which splits each benchmark case that compiles
three ways (round-robin into 3, and by principal and by resource constraint, hashed into at most 8; the
templates and links are one more part) and checks both loaders and every entry point against
cedar-policy on the whole set and against one compiled policy set of the whole set. The entity overlay and the slicing
theorems do not cover `MultiSession` (`GUARANTEES.md`, G21).
