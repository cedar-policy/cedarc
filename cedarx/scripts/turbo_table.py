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

"""The turbo table of docs/DESIGN.md (§6.4): the `turbo` and `turbo-memo` builds against the default build.

    scripts/turbo_table.py [--invocations N] [--rounds R] [--ms M] [--write-design] [--rows FILE]

Builds `examples/kbench.rs` three times (the default features, plus `turbo`, plus `turbo-memo`),
copies the three binaries, and runs them alternately, pinned to core 31 (`taskset -c 31`), on the cases
of `docs/figures/bench-rows.json` (the cases of the §6 table; the cedar-examples cases are read from `$CEDAR_EXAMPLES`, the
`cbm/` tasks from `$CEDAR_BENCHMARKING_CORPUS`). Each run prints, for each case, the minimum over R rounds of M ms of the mean
time per request of `UncheckedPolicySet::decide` (the decision program) and `is_authorized_into` (the full
program). The table keeps, for each build, the minimum over the N invocations; the rotation of the order
of the builds between invocations is the one `ab.py` uses for two. This is done for the sets loaded by
`from_bytes` (the loader of the §6 table) and by `from_bytes_with` (the load-time rewrites of
`BYTECODE_DESIGN.md` §6.8, which the memo gate and the hint tables need).

Prints a markdown table; `--write-design` also replaces the table between the `turbo-table` markers of
DESIGN.md and writes the rows to `docs/figures/turbo-rows.json` (or to `$TURBO_ROWS`); `--rows path`
renders rows again without running. `scripts/turbo_chart.py` draws the figures from that file.
"""
import argparse
import datetime
import json
import math
import os
import platform
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
INTEGRATION = ROOT / "cedarx-integration"
DESIGN = ROOT / "docs" / "DESIGN.md"
FIGS = ROOT / "docs" / "figures"
ROWS = FIGS / "turbo-rows.json"
BEGIN, END = "<!-- turbo-table:begin -->", "<!-- turbo-table:end -->"
BUILDS = [("default", ""), ("turbo", "turbo"), ("turbo-memo", "turbo-memo")]
LOADERS = [("from_bytes", "0"), ("from_bytes_with", "1")]
THRESHOLD = 0.03


def build(tmp):
    exes = {}
    for name, feats in BUILDS:
        subprocess.run(["cargo", "build", "--offline", "--release", "-j4", "--features", feats,
                        "--example", "kbench"], cwd=INTEGRATION, check=True)
        exe = Path(tmp) / f"kbench_{name}"
        shutil.copy(INTEGRATION / "target/release/examples/kbench", exe)
        exes[name] = str(exe)
    return exes


def measure(exes, cases, inv, rounds, ms):
    """loader -> build -> case -> [decision ns, full ns], the minimum over the invocations."""
    env = dict(os.environ)
    names = [b for b, _ in BUILDS]
    out = {}
    for loader, optims in LOADERS:
        best = {b: {} for b in names}
        for i in range(inv):
            order = names[i % len(names):] + names[:i % len(names)]
            for b in order:
                print(f"{loader} invocation {i} {b}", file=sys.stderr, flush=True)
                res = subprocess.run(["taskset", "-c", "31", exes[b], ",".join(cases), str(rounds), str(ms)],
                                     env=dict(env, KBENCH_OPTIMS=optims), capture_output=True, text=True, check=True).stdout
                for line in res.splitlines():
                    case, d, f = line.split()
                    cur = best[b].setdefault(case, [float("inf")] * 2)
                    cur[0], cur[1] = min(cur[0], float(d)), min(cur[1], float(f))
        out[loader] = best
    return out


def geomean(xs):
    return math.exp(sum(math.log(x) for x in xs) / len(xs))


def render(data, write):
    rows, times = data["rows"], data["times"]
    lines = [
        f"Measured {data['date']} on one {data['cpu']}, by `cedarx/scripts/turbo_table.py`: {data['invocations']} invocations",
        f"of `examples/kbench.rs` per build, alternating the builds, each the minimum over {data['rounds']} rounds of",
        f"{data['ms']} ms, pinned to core 31. The builds are the default kernel, `turbo`",
        "and `turbo-memo` (which includes `turbo`). Mean ns per request on the same requests as the",
        "authorization table above; the ratio is the build's time over the default build's, so a",
        "ratio below 1 is faster than the default build. The decision columns run `decide` on the",
        "decision program, the full columns `is_authorized_into` on the full program.",
        "",
    ]
    for loader, _ in LOADERS:
        t = times[loader]
        lines += [f"Sets loaded by `{loader}`:", "",
                  "| case | entities | policies | decision: default | turbo | turbo / default | turbo-memo | turbo-memo / default | turbo-memo / turbo "
                  "| full: default | turbo | turbo / default | turbo-memo | turbo-memo / default | turbo-memo / turbo |",
                  "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|"]
        rat = {k: [] for k in ("td", "md", "tf", "mf", "mtd", "mtf")}
        for r in rows:
            c = r["case"]
            d0, f0 = t["default"][c]
            dt, ft = t["turbo"][c]
            dm, fm = t["turbo-memo"][c]
            for k, v in (("td", dt / d0), ("md", dm / d0), ("tf", ft / f0), ("mf", fm / f0), ("mtd", dm / dt), ("mtf", fm / ft)):
                rat[k].append(v)
            lines.append(f"| `{c}` | {r['entities']} | {r['policies']} | {d0:.1f} | {dt:.1f} | {dt / d0:.3f} | {dm:.1f} | {dm / d0:.3f} | {dm / dt:.3f} "
                         f"| {f0:.1f} | {ft:.1f} | {ft / f0:.3f} | {fm:.1f} | {fm / f0:.3f} | {fm / ft:.3f} |")
        lines += ["", f"Summary over the {len(rows)} cases, ratio over the default build; *faster* and *slower* are "
                  f"more than {THRESHOLD * 100:.0f}% below and above 1 (the last two rows are the ratio over `turbo`, not over the default build):", "",
                  "| build and program | geometric mean | faster | within 3% | slower |", "|---|---:|---:|---:|---:|"]
        for k, label in (("td", "turbo, decision"), ("tf", "turbo, full"),
                         ("md", "turbo-memo, decision"), ("mf", "turbo-memo, full"),
                         ("mtd", "turbo-memo over turbo, decision"), ("mtf", "turbo-memo over turbo, full")):
            v = rat[k]
            fast = sum(x < 1 - THRESHOLD for x in v)
            slow = sum(x > 1 + THRESHOLD for x in v)
            lines.append(f"| {label} | {geomean(v):.3f} | {fast} | {len(v) - fast - slow} | {slow} |")
        lines.append("")
    table = "\n".join(lines).rstrip("\n")
    print(table)
    if write:
        text = DESIGN.read_text()
        a, b = text.index(BEGIN) + len(BEGIN), text.index(END)
        DESIGN.write_text(text[:a] + "\n" + table + "\n" + text[b:])
        print(f"wrote {DESIGN}", file=sys.stderr)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--invocations", type=int, default=4)
    ap.add_argument("--rounds", type=int, default=10)
    ap.add_argument("--ms", type=int, default=100)
    ap.add_argument("--write-design", action="store_true")
    ap.add_argument("--rows", help="render the rows a run wrote instead of running")
    args = ap.parse_args()
    if args.rows:
        render(json.loads(Path(args.rows).read_text()), args.write_design)
        return
    bench = json.loads((FIGS / "bench-rows.json").read_text())["rows"]
    rows = [{"case": r["case"], "entities": r["entities"], "policies": r["policies"]} for r in bench]
    with tempfile.TemporaryDirectory() as tmp:
        exes = build(tmp)
        times = measure(exes, [r["case"] for r in rows], args.invocations, args.rounds, args.ms)
    cpu = platform.machine()
    try:
        cpu = next(l.split(":", 1)[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name"))
    except (OSError, StopIteration):
        pass
    data = {"rows": rows, "times": times, "date": datetime.date.today().isoformat(), "cpu": cpu,
            "invocations": args.invocations, "rounds": args.rounds, "ms": args.ms}
    dest = os.environ.get("TURBO_ROWS") or (ROWS if args.write_design else None)
    if dest:
        Path(dest).write_text(json.dumps(data, indent=1) + "\n")
    render(data, args.write_design)


if __name__ == "__main__":
    main()
