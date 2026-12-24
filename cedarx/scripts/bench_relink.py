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

"""The relinking table of docs/DESIGN.md (§6.2).

    scripts/bench_relink.py [--write-design] [--rows FILE]

Runs `cargo run --release --example relink` on the bench cases
with templates: `cedarc relink` against `cedarc --full` of the same set, the
load of the relinked artifact with and without section 2, cedar-policy's
`PolicySet::link`/`unlink`, and the in-process times of the Rust `cedarc`'s
`cedarc::relink` and `cedarc::compile_policy_set_encoded` (its example `relink_bench`).
Prints a markdown table. `--write-design` also replaces the text between the
`relink-table` markers of DESIGN.md and writes the rows to
`docs/figures/relink-rows.json` (or to `$RELINK_ROWS` if set); `--rows path`
renders saved rows without running. Needs
`cargo build --release --bin cedarc --example relink_bench` in cedarc/ first: the process columns run the binary.
"""
import argparse
import datetime
import json
import os
import platform
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
INTEGRATION = ROOT / "cedarx-integration"
DESIGN = ROOT / "docs" / "DESIGN.md"
ROWS = ROOT / "docs" / "figures" / "relink-rows.json"
BEGIN, END = "<!-- relink-table:begin -->", "<!-- relink-table:end -->"


def ms(x):
    return f"{x:.1f}" if x >= 10 else f"{x:.2f}"


def us(x):
    if x >= 1e4:
        return f"{x / 1e3:.1f} ms"
    if x >= 100:
        return f"{x:.0f}"
    if x >= 10:
        return f"{x:.1f}"
    return f"{x:.2f}"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write-design", action="store_true")
    ap.add_argument("--rows", help="render saved rows instead of running")
    args = ap.parse_args()
    if args.rows:
        saved = json.loads(Path(args.rows).read_text())
        render(args, saved["rows"], saved["date"], saved["cpu"])
        return
    with tempfile.TemporaryDirectory() as tmp:
        js = Path(tmp) / "relink.json"
        env = dict(os.environ, RELINK_JSON=str(js))
        subprocess.run(
            ["cargo", "run", "--offline", "--release",
             "--example", "relink"],
            cwd=INTEGRATION, env=env, capture_output=True, text=True, check=True)
        rows = [json.loads(l) for l in js.read_text().splitlines() if l.strip()]
    date = datetime.date.today().isoformat()
    cpu = platform.machine()
    try:
        cpu = next(l.split(":", 1)[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name"))
    except (OSError, StopIteration):
        pass
    dest = os.environ.get("RELINK_ROWS") or (ROWS if args.write_design else None)
    if dest:
        Path(dest).write_text(json.dumps({"rows": rows, "date": date, "cpu": cpu}, indent=1) + "\n")
    render(args, rows, date, cpu)


def render(args, rows, date, cpu):
    lines = [
        f"Measured {date} on one {cpu}, one run, by `cedarx/scripts/bench_relink.py`.",
        "The base is the case's set with its links, compiled by `cedarc --full`; each row",
        "adds N links or removes 10, by `cedarc relink` and by a full `cedarc --full` of",
        "the changed set (both as a process, mean of 5 runs), and in one process",
        "(the Rust `cedarc`'s `cedarc::relink` and `cedarc::compile_policy_set_encoded`, by",
        "`cedarc/examples/relink_bench.rs`). The loads are",
        "`UncheckedPolicySet::<Full>::from_bytes` of the relinked artifact, with and without",
        "section 2; cedar-policy is N calls of `PolicySet::link` (or `unlink`) on a",
        "clone of the base set.",
        "",
        "| case | links | change | cedarc relink (ms) | relink in process (ms) | cedarc --full (ms) "
        "| compile in process (ms) | from_bytes (µs) | from_bytes without section 2 (µs) "
        "| cedar-policy link/unlink (µs) |",
        "|---|---:|---|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for r in rows:
        lines.append(
            f"| `{r['case']}` | {r['links']} | {r['op']} {r['n']} | {ms(r['relink_ms'])} "
            f"| {ms(r['inproc_relink_ns'] / 1e6)} | {ms(r['compile_ms'])} | {ms(r['inproc_compile_ns'] / 1e6)} "
            f"| {us(r['load_us'])} | {us(r['load_nosec2_us'])} | {us(r['cedar_us'])} |")
    table = "\n".join(lines)
    print(table)
    if args.write_design:
        text = DESIGN.read_text()
        a, b = text.index(BEGIN) + len(BEGIN), text.index(END)
        DESIGN.write_text(text[:a] + "\n" + table + "\n" + text[b:])
        print(f"wrote {DESIGN}", file=sys.stderr)


if __name__ == "__main__":
    main()
