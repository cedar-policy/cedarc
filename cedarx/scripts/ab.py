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

"""Compare two builds of examples/kbench.rs, running them alternately.

    scripts/ab.py <kbench A> <kbench B> <cases> [invocations] [rounds] [ms]

Each invocation runs both builds pinned to one core, in the order A, B in the even
invocations and B, A in the odd ones; the table shows, for each case, the minimum over
the invocations of the time per request of `decide` and `is_authorized`, and the ratio
B/A. Build it with `cargo build --release --example kbench` in `cedarx-integration/`, and copy the build to keep it: `cp target/release/examples/kbench
/tmp/kbench_a`. A build compiles with the `cedarc` library it was built against: to compare
two compilers, build `kbench` against each."""
import os
import subprocess
import sys

a, b, cases = sys.argv[1:4]
inv = int(sys.argv[4]) if len(sys.argv) > 4 else 5
rounds = sys.argv[5] if len(sys.argv) > 5 else "15"
ms = sys.argv[6] if len(sys.argv) > 6 else "100"
best = {}
for i in range(inv):
    for tag, exe in ((("A", a), ("B", b)) if i % 2 == 0 else (("B", b), ("A", a))):
        out = subprocess.run(["taskset", "-c", "31", exe, cases, rounds, ms],
                             capture_output=True, text=True, check=True).stdout
        for line in out.splitlines():
            name, d, f = line.split()
            cur = best.setdefault((name, tag), [float("inf")] * 2)
            cur[0] = min(cur[0], float(d))
            cur[1] = min(cur[1], float(f))
print(f"{'case':18s} {'dec A':>9s} {'dec B':>9s} {'B/A':>6s}   {'full A':>9s} {'full B':>9s} {'B/A':>6s}")
for name in cases.split(","):
    (da, fa), (db, fb) = best[(name, "A")], best[(name, "B")]
    print(f"{name:18s} {da:9.1f} {db:9.1f} {db / da:6.3f}   {fa:9.1f} {fb:9.1f} {fb / fa:6.3f}")
