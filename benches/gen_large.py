#!/usr/bin/env python3
# Copyright Cedar Contributors
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#      https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""Generate the two large benchmark fixtures, `large_context` and `large_hierarchy`.

The Lean benchmark (`spec/Bench/Main.lean`, `largeCtxFixture`
and `largeHierFixture`) builds the same policies, entities and request from the
same formulas; keep the two in sync when changing a parameter.

large_context: P policies of C conjuncts each over a context of F longs, F
strings and a set of strings. No entity is read. Every conjunct holds except the
last, `context.n0 == i`, which holds only for the last policy, so every policy
is evaluated to its end and the request is allowed by the last one.

large_hierarchy: a tree of groups and a tree of folders (branching B, depth D),
U users each in M leaf groups, U documents each in one leaf folder with an
owner. Policy i: `principal in` an ancestor group of the requesting user,
`resource in` an ancestor folder of the requested document, then attribute
reads and `resource.owner in` a leaf group the owner is not in, except for the
last policy, whose group is the root. Every policy reads the store several
times; only the last one is satisfied.

Run from this directory: `python3 gen_large.py`.
"""

import json
import os

# large_context
P_CTX, C_CTX, F_CTX = 100, 40, 20
# large_hierarchy
B, D, U, M, P_HIER = 10, 4, 2000, 5, 100

here = os.path.dirname(os.path.abspath(__file__))


def write(name, schema, policies, entities, request):
    d = os.path.join(here, name)
    os.makedirs(d, exist_ok=True)
    with open(os.path.join(d, "schema.cedarschema"), "w") as f:
        f.write(schema)
    with open(os.path.join(d, "policy.cedar"), "w") as f:
        f.write(policies)
    with open(os.path.join(d, "entities.json"), "w") as f:
        json.dump(entities, f)
    with open(os.path.join(d, "request.json"), "w") as f:
        json.dump(request, f)


def ctx_conjunct(i, j):
    k = j % F_CTX
    kind = j % 4
    if kind == 0:
        return f"context.n{k} + {i} < 1000000"
    if kind == 1:
        return f'context.s{k} == "v{k}"'
    if kind == 2:
        return f'context.tags.contains("t{j % 10}")'
    return f"context.n{k} * 2 >= 0"


def large_context():
    fields = [f"n{k}: Long" for k in range(F_CTX)] + [f"s{k}: String" for k in range(F_CTX)]
    fields.append("tags: Set<String>")
    schema = (
        "entity User;\nentity Doc;\n"
        "action read appliesTo { principal: [User], resource: [Doc], context: { "
        + ", ".join(fields)
        + " } };\n"
    )
    pols = []
    for i in range(P_CTX):
        conds = [ctx_conjunct(i, j) for j in range(C_CTX - 1)] + [f"context.n0 == {i}"]
        pols.append(
            f'@id("p{i}")\npermit (principal, action == Action::"read", resource) when {{\n  '
            + " &&\n  ".join(conds)
            + "\n};\n"
        )
    ctx = {f"n{k}": (P_CTX - 1 if k == 0 else k) for k in range(F_CTX)}
    ctx.update({f"s{k}": f"v{k}" for k in range(F_CTX)})
    ctx["tags"] = [f"t{m}" for m in range(10)]
    request = {
        "principal": 'User::"alice"',
        "action": 'Action::"read"',
        "resource": 'Doc::"d"',
        "context": ctx,
    }
    write("large_context", schema, "".join(pols), [], request)


# The tree: nodes 0..N-1, parent(k) = (k - 1) // B, leaves are the last B^(D-1).
N_TREE = sum(B**l for l in range(D))
FIRST_LEAF = N_TREE - B ** (D - 1)
N_LEAVES = B ** (D - 1)


def chain(k):
    """k and its ancestors in the tree."""
    out = [k]
    while k > 0:
        k = (k - 1) // B
        out.append(k)
    return out


def user_leaves(k):
    return [FIRST_LEAF + (k * 37 + m * 101) % N_LEAVES for m in range(M)]


def doc_leaf(k):
    return FIRST_LEAF + (k * 53) % N_LEAVES


def user_groups(k):
    """The groups user k is in, transitively, sorted."""
    return sorted({g for leaf in user_leaves(k) for g in chain(leaf)})


def doc_folders(k):
    return sorted(chain(doc_leaf(k)))


def hier_policy(i):
    """(principal group, resource folder, owner group) of policy i."""
    ug = user_groups(0)
    df = doc_folders(0)
    owner_groups = set(user_groups(1))
    other = [g for g in range(FIRST_LEAF, N_TREE) if g not in owner_groups]
    c = 0 if i == P_HIER - 1 else other[i % len(other)]
    return ug[i % len(ug)], df[i % len(df)], c


def large_hierarchy():
    schema = (
        "entity Group in [Group];\n"
        "entity User in [Group] { level: Long };\n"
        "entity Folder in [Folder];\n"
        "entity Doc in [Folder] { owner: User };\n"
        "action read appliesTo { principal: [User], resource: [Doc] };\n"
    )
    ents = []
    for k in range(N_TREE):
        parents = [] if k == 0 else [{"type": "Group", "id": f"g{(k - 1) // B}"}]
        ents.append({"uid": {"type": "Group", "id": f"g{k}"}, "attrs": {}, "parents": parents})
    for k in range(N_TREE):
        parents = [] if k == 0 else [{"type": "Folder", "id": f"f{(k - 1) // B}"}]
        ents.append({"uid": {"type": "Folder", "id": f"f{k}"}, "attrs": {}, "parents": parents})
    for k in range(U):
        ents.append(
            {
                "uid": {"type": "User", "id": f"u{k}"},
                "attrs": {"level": k % 10},
                "parents": [{"type": "Group", "id": f"g{g}"} for g in user_leaves(k)],
            }
        )
    for k in range(U):
        ents.append(
            {
                "uid": {"type": "Doc", "id": f"d{k}"},
                "attrs": {"owner": {"__entity": {"type": "User", "id": f"u{(k + 1) % U}"}}},
                "parents": [{"type": "Folder", "id": f"f{doc_leaf(k)}"}],
            }
        )
    pols = []
    for i in range(P_HIER):
        a, b, c = hier_policy(i)
        pols.append(
            f'@id("p{i}")\npermit (principal in Group::"g{a}", action == Action::"read", '
            f'resource in Folder::"f{b}") when {{\n'
            f"  principal.level >= 0 && resource.owner.level < 100 &&\n"
            f'  resource.owner in Group::"g{c}"\n}};\n'
        )
    request = {
        "principal": 'User::"u0"',
        "action": 'Action::"read"',
        "resource": 'Doc::"d0"',
        "context": {},
    }
    write("large_hierarchy", schema, "".join(pols), ents, request)


large_context()
large_hierarchy()
