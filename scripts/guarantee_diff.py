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

"""Say what changed between two guarantee lock directories (old, new).

    scripts/guarantee_diff.py guarantees /tmp/new-guarantees

For each package: guarantees that were added, removed, or whose closure hash changed (with the
constants whose hash changed), and changes of the axioms. Then the pins and the trusted constructs.
"""
import os
import re
import sys


def read_lock(path):
    """tag -> (theorem, axioms, closure); constants: name -> (kind, hash, tags)"""
    gs, cs = {}, {}
    if not os.path.exists(path):
        return gs, cs
    cur = None
    in_consts = False
    for line in open(path):
        line = line.rstrip("\n")
        m = re.match(r"^\[([A-Z0-9-]+)\] (\S+)$", line)
        if m:
            cur = (m.group(1), m.group(2))
            gs[cur] = {"axioms": "", "closure": ""}
            continue
        if line.startswith("## repository constants"):
            in_consts = True
            cur = None
            continue
        if cur and line.startswith("  axioms:"):
            gs[cur]["axioms"] = line.split(":", 1)[1].strip()
        elif cur and line.startswith("  closure:"):
            gs[cur]["closure"] = line.split(":", 1)[1].strip()
        elif in_consts and line and not line.startswith("#") and not line.startswith("## "):
            parts = line.split()
            if len(parts) >= 3:
                cs[parts[1]] = (parts[0], parts[2], parts[3:])
        elif line.startswith("## external"):
            in_consts = False
            gs[("external", "")] = {"axioms": "", "closure": line}
    return gs, cs


def main(old, new):
    pkgs = sorted(f[:-5] for f in os.listdir(os.path.join(new, "lock")) if f.endswith(".lock"))
    for p in pkgs:
        og, oc = read_lock(os.path.join(old, "lock", p + ".lock"))
        ng, nc = read_lock(os.path.join(new, "lock", p + ".lock"))
        lines = []
        for k in sorted(set(og) | set(ng)):
            if k not in og:
                lines.append(f"  added guarantee [{k[0]}] {k[1]}")
            elif k not in ng:
                lines.append(f"  REMOVED guarantee [{k[0]}] {k[1]}")
            else:
                if og[k]["axioms"] != ng[k]["axioms"]:
                    lines.append(f"  axioms changed [{k[0]}] {k[1]}: {og[k]['axioms']} -> {ng[k]['axioms']}")
                if og[k]["closure"].split(" ")[0] != ng[k]["closure"].split(" ")[0] and k[0] != "external":
                    lines.append(f"  meaning changed [{k[0]}] {k[1]}")
        for n in sorted(set(oc) | set(nc)):
            if n not in oc:
                lines.append(f"    + {nc[n][0]} {n} (used by {', '.join(nc[n][2])})")
            elif n not in nc:
                lines.append(f"    - {oc[n][0]} {n}")
            elif oc[n][1] != nc[n][1]:
                lines.append(f"    ~ {nc[n][0]} {n} (used by {', '.join(nc[n][2])})")
        if lines:
            print(f"package {p}:")
            print("\n".join(lines))
    for f in ["pins.lock", "trusted.lock"]:
        a = os.path.join(old, f)
        b = os.path.join(new, f)
        if open(a).read() != open(b).read():
            print(f"{f} changed")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
