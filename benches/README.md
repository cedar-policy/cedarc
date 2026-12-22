# benches/

The fixtures of the differential tests and the benchmarks that are written for this repository.
The use cases of cedar-examples and the tasks of cedar-benchmarking are read in place from their
own repositories (`$CEDAR_EXAMPLES`, `$CEDAR_BENCHMARKING_CORPUS`). Each directory has a schema
(`schema.cedarschema`), a policy set (`policy.cedar`), entities (`entities.json`), and either one
request (`request.json`) or contexts to generate requests from (`queries/<action>/c<n>.json`;
the requests are every principal, action and resource of the schema over the entities, with each
context). `gen_domains.py` writes the generated ones (`python3 gen_domains.py`, deterministic) and
describes the deployment that each models; `gen_large.py` writes the two large ones.

## `guard_*`: a safe leading conjunct, then an entity read

Written by `guard_shapes()` in `gen_domains.py`, for `../docs/COMPILER_PASSES.md` §3
(the leading conjuncts of a policy that cannot raise an error are tested before its error
handler). They share one schema (users in teams, documents with an owner, a classification and
tags; a context with an address, a flag, a region and an hour), 20 permits each, 6 contexts, 8
principals and 6 documents (378 requests with the non-entity UIDs). Each has the shape of an
attribute-based policy: a check on the request that cannot fail, then a read of an entity
attribute, which can (the entity can be missing from the store).

| directory | the policies | what it shows |
|---|---|---|
| `guard_has_role` | `principal has role && principal.role == "rK" && resource.owner == principal` | a prefix of two (a `has` and the read it guards), usually false at the second |
| `guard_ip_range` | `context.sourceIp.isInRange(ip("10.K.0.0/16")) && resource.classification.level <= principal.clearance` | one conjunct that is an extension call, usually false |
| `guard_flag_true` | `context.mfa && resource.owner == principal && resource.classification.level >= K` | a prefix that is usually true; the read is in the middle of a condition nested to the left |
| `guard_flag_false` | `context.region == "rK" && resource.owner == principal` | a prefix that is usually false |
| `guard_middle` | `context.region == "rK" && resource.owner == principal && resource.classification.level >= K` | as `guard_flag_false`, with the read in the middle of three conjuncts |
| `guard_three` | `context.mfa && context.hour < H && context.region == "rK" && resource.owner == principal` | a prefix of three |
| `guard_scope_in` | `permit (principal in Team::"tK", action == Action::"view", resource is Doc) when { resource.owner == principal && .. }` | the prefix is a scope, as in the group scopes of `k8s_authz` |
| `guard_or_reads` | `resource.tags.contains("tK") \|\| principal in resource.owner.team` | no safe prefix: both operands read an entity. The rule does not apply |
