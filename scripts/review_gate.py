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

"""The review gate: does a pull request need a human review? (guarantees/README.md)

    scripts/review_gate.py classify FILE...        say which files need a review
    scripts/review_gate.py proofs-needed BASE HEAD  exit 0 if the proofs workflow has to run
    scripts/review_gate.py gate                     set the `review-gate` status of a pull request
    scripts/review_gate.py selftest

`gate` runs in `.github/workflows/review-gate.yml`. It reads the files and the reviews of the pull
request through the GitHub API and runs no code of the pull request. It sets the commit status
`review-gate` to success when every changed file is covered by the proofs
(`guarantees/review-paths.txt`), or when a member of the reviewing team has approved the head
commit; and to pending otherwise. The environment holds GH_TOKEN, REPO, PR_NUMBER, HEAD_SHA, and
optionally REVIEW_TEAM (`org/team-slug`, read with GATE_TOKEN, which needs the `read:org` scope).
Without REVIEW_TEAM a reviewer counts if they have write access to the repository.
"""
import fnmatch
import json
import os
import re
import subprocess
import sys

RULES_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "guarantees", "review-paths.txt")

# Files that make the proofs workflow run, besides the covered ones.
PROOF_TRIGGERS = [
    r"^guarantees/",
    r"^GUARANTEES\.md$",
    r"^scripts/(guarantee_|check_no_sorry)",
    r"^\.github/workflows/(proofs|ci)\.yml$",
]


def load_rules(text):
    rules = []
    for raw in text.splitlines():
        line = raw.split("#", 1)[0].strip()
        if not line:
            continue
        sign, _, path = line.partition(" ")
        if sign not in ("+", "-") or not path.strip():
            raise ValueError(f"cannot parse: {raw}")
        rules.append((sign == "+", path.strip()))
    return rules


def matches(path, pat):
    if pat.endswith("/"):
        return path.startswith(pat)
    if "*" in pat:
        return fnmatch.fnmatchcase(path, pat)
    return path == pat


def covered(path, rules):
    """True if the proofs cover the file: the last matching line is a `+`."""
    ok = False
    for plus, pat in rules:
        if matches(path, pat):
            ok = plus
    return ok


def needs_review(files, rules):
    return [f for f in files if not covered(f, rules)]


def proofs_needed(files, rules):
    return any(covered(f, rules) or any(re.search(p, f) for p in PROOF_TRIGGERS) for f in files)


def verdict(files, rules, approved):
    """(state, description) of the gate."""
    rv = needs_review(files, rules)
    if not rv:
        return "success", "every changed file is covered by the proofs; CI decides"
    shown = ", ".join(rv[:3]) + (f" and {len(rv) - 3} more" if len(rv) > 3 else "")
    if approved:
        return "success", f"approved by a reviewer; needed for {shown}"
    return "pending", f"needs a review: {shown}"


def gh(*args, token=None, check=True):
    env = dict(os.environ)
    if token:
        env["GH_TOKEN"] = token
    r = subprocess.run(["gh", *args], capture_output=True, text=True, env=env)
    if check and r.returncode != 0:
        raise RuntimeError(f"gh {' '.join(args)}: {r.stderr.strip()}")
    return r


def paged(path):
    out = json.loads("[" + gh("api", "--paginate", "--slurp", path).stdout.strip() + "]")[0]
    return [x for page in out for x in page] if out and isinstance(out[0], list) else out


def is_reviewer(user, repo, team):
    if team:
        r = gh("api", f"orgs/{team.split('/')[0]}/teams/{team.split('/')[1]}/memberships/{user}",
               token=os.environ.get("GATE_TOKEN"), check=False)
        return r.returncode == 0 and json.loads(r.stdout).get("state") == "active"
    r = gh("api", f"repos/{repo}/collaborators/{user}/permission", check=False)
    return r.returncode == 0 and json.loads(r.stdout).get("permission") in ("admin", "maintain", "write")


def run_gate():
    repo, pr, sha = os.environ["REPO"], os.environ["PR_NUMBER"], os.environ["HEAD_SHA"]
    team = os.environ.get("REVIEW_TEAM") or None
    rules = load_rules(open(RULES_FILE).read())
    files = [f["filename"] for f in paged(f"repos/{repo}/pulls/{pr}/files")]
    # Renames count for both paths.
    for f in paged(f"repos/{repo}/pulls/{pr}/files"):
        if f.get("previous_filename"):
            files.append(f["previous_filename"])
    author = json.loads(gh("api", f"repos/{repo}/pulls/{pr}").stdout)["user"]["login"]
    latest = {}
    for rv in paged(f"repos/{repo}/pulls/{pr}/reviews"):
        if rv["commit_id"] == sha and rv["state"] in ("APPROVED", "CHANGES_REQUESTED", "DISMISSED"):
            latest[rv["user"]["login"]] = rv["state"]
    approved = any(st == "APPROVED" and u != author and is_reviewer(u, repo, team) for u, st in latest.items())
    state, desc = verdict(files, rules, approved)
    gh("api", f"repos/{repo}/statuses/{sha}", "-f", f"state={state}", "-f", "context=review-gate",
       "-f", f"description={desc[:140]}")
    print(state, desc)


def selftest():
    rules = load_rules(open(RULES_FILE).read())
    cov = ["spec/CedarcSpec/Exec/Compiler.lean", "cedarc/kernel/src/comb.rs", "cedarx/verif/KernelProofs/Fuse.lean",
           "cedarc/verif/Kernel/Funs.lean", "spec/CedarxProto.lean"]
    rev = ["cedarx/src/lib.rs", "cedarc/src/main.rs", "guarantees/manifest.txt", "guarantees/review-paths.txt",
           "scripts/review_gate.py", ".github/workflows/ci.yml", "cedarc/verif/Kernel/FunsExternal.lean",
           "cedarc/kernel/Cargo.toml", "cedarc/verif/lake-manifest.json", "spec/lakefile.lean", "spec/Tools/GuaranteeLock.lean",
           "spec/Tests/Main.lean", "spec/Cli/Cedarc.lean", "cedarc/kernel/tests/tree.rs", "docs/DESIGN.md", "GUARANTEES.md",
           "benches/k8s_authz/policies.cedar", "cedarx-integration/tests/x.rs", "some/new/file"]
    bad = [f for f in cov if not covered(f, rules)] + [f for f in rev if covered(f, rules)]
    assert not bad, f"misclassified: {bad}"
    assert verdict(cov, rules, False)[0] == "success"
    assert verdict(cov + rev[:1], rules, False)[0] == "pending"
    assert verdict(cov + rev[:1], rules, True)[0] == "success"
    assert verdict([], rules, False)[0] == "success"
    assert proofs_needed(["cedarc/kernel/src/comb.rs"], rules) and not proofs_needed(["docs/DESIGN.md", "cedarx/src/lib.rs"], rules)
    # Every covered directory makes the proofs run, so a covered change is always checked by them.
    for plus, pat in rules:
        if plus:
            probe = pat + "x" if pat.endswith("/") else pat
            assert proofs_needed([probe], rules), pat
    print("review_gate selftest ok")


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else ""
    rules = load_rules(open(RULES_FILE).read()) if cmd in ("classify", "proofs-needed") else None
    if cmd == "classify":
        for f in sys.argv[2:]:
            print(("covered      " if covered(f, rules) else "needs review ") + f)
    elif cmd == "proofs-needed":
        diff = subprocess.run(["git", "diff", "--name-only", sys.argv[2], sys.argv[3]], capture_output=True, text=True, check=True)
        sys.exit(0 if proofs_needed(diff.stdout.split(), rules) else 1)
    elif cmd == "gate":
        run_gate()
    elif cmd == "selftest":
        selftest()
    else:
        print(__doc__)
        sys.exit(2)
