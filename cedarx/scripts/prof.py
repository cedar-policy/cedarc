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

"""Profile one case with the SIGPROF sampler of examples/prof.rs.

    scripts/prof.py <case> [full|decide] [seconds] [--lines]

Prints the share of samples per function, with inlined functions attributed
to the innermost one (addr2line -i), and the share per outermost function.
With --lines, per source line of the innermost function."""
import collections
import os
import subprocess
import sys
import tempfile

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.join(os.path.dirname(os.path.dirname(here)), "cedarx-integration")
args = [a for a in sys.argv[1:] if not a.startswith("--")]
lines = "--lines" in sys.argv
subprocess.run(
    ["cargo", "build", "--release", "--example", "prof"],
    cwd=root, check=True, capture_output=True)
exe = os.path.join(root, "target/release/examples/prof")
with tempfile.TemporaryDirectory() as d:
    out = os.path.join(d, "samples")
    env = dict(os.environ, PROF_OUT=out)
    r = subprocess.run(["taskset", "-c", "31", exe] + args, env=env, capture_output=True, text=True)
    sys.stderr.write(r.stderr)
    addrs = open(out).read().split()
counts = collections.Counter(int(a, 16) for a in addrs)
uniq = [format(a, "x") for a in counts]
res = subprocess.run(["addr2line", "-e", exe, "-f", "-i", "-C", "-a"] + uniq,
                     capture_output=True, text=True).stdout.splitlines()
# Output: address line, then (function, file:line) pairs, innermost first.
inner, outer, where = collections.Counter(), collections.Counter(), collections.Counter()
i = 0
total = sum(counts.values())
while i < len(res):
    a = res[i]
    i += 1
    frames = []
    while i < len(res) and not res[i].startswith("0x"):
        frames.append((res[i], res[i + 1] if i + 1 < len(res) else "?"))
        i += 2
    c = counts.get(int(a, 16), 0)
    if not frames:
        continue
    inner[frames[0][0]] += c
    outer[frames[-1][0]] += c
    where[(frames[0][0], frames[0][1].split(" ")[0].split("/")[-1])] += c


def short(n):
    return n if len(n) < 110 else n[:107] + "..."


print(f"{total} samples")
print("innermost function:")
for n, c in inner.most_common(25):
    print(f"{100 * c / total:6.1f}%  {short(n)}")
print("outermost function:")
for n, c in outer.most_common(12):
    print(f"{100 * c / total:6.1f}%  {short(n)}")
if lines:
    print("innermost line:")
    for (n, l), c in where.most_common(40):
        print(f"{100 * c / total:6.1f}%  {l:28} {short(n)}")
