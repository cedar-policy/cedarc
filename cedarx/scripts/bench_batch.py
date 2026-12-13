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

"""The batched-authorization tables of docs/DESIGN.md (§6).

    scripts/bench_batch.py [--secs S] [--write-design] [--rows FILE]

Runs `cargo run --release --example batch` (S seconds per
measurement, default 0.3): the policies and the entities are loaded once, by
the fastest loader of each side, and then N = 10, 100 and 1000 requests are
authorized, by cedar-policy and by cedarx (the full program). Prints two
markdown tables. `--write-design` replaces the text between the `batch-table`
markers of DESIGN.md and writes the rows to `docs/figures/batch-rows.json`
(or to `$BATCH_ROWS`); `--rows path` renders saved rows without running.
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

sys.path.insert(0, str(Path(__file__).resolve().parent))
from bench_table import ratio, us  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
INTEGRATION = ROOT / "cedarx-integration"
DESIGN = ROOT / "docs" / "DESIGN.md"
ROWS = ROOT / "docs" / "figures" / "batch-rows.json"
BEGIN, END = "<!-- batch-table:begin -->", "<!-- batch-table:end -->"
SIZES = (10, 100, 1000)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--secs", default="0.3")
    ap.add_argument("--write-design", action="store_true")
    ap.add_argument("--rows", help="render saved rows instead of running")
    args = ap.parse_args()
    if args.rows:
        saved = json.loads(Path(args.rows).read_text())
        args.secs = saved["secs"]
        render(args, saved["rows"], saved["skipped"], saved["date"], saved["cpu"])
        return
    with tempfile.TemporaryDirectory() as tmp:
        js = Path(tmp) / "batch.json"
        env = dict(os.environ, BENCH_JSON=str(js))
        out = subprocess.run(
            ["cargo", "run", "--offline", "--release",
             "--example", "batch", "--", args.secs],
            cwd=INTEGRATION, env=env, capture_output=True, text=True, check=True).stdout
        skipped = [l[len("skipped "):] for l in out.splitlines() if l.startswith("skipped ")]
        rows = [json.loads(l) for l in js.read_text().splitlines() if l.strip()]
    date = datetime.date.today().isoformat()
    cpu = platform.machine()
    try:
        cpu = next(l.split(":", 1)[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name"))
    except (OSError, StopIteration):
        pass
    dest = os.environ.get("BATCH_ROWS") or (ROWS if args.write_design else None)
    if dest:
        Path(dest).write_text(json.dumps(
            {"rows": rows, "skipped": skipped, "date": date, "cpu": cpu, "secs": args.secs},
            indent=1) + "\n")
    render(args, rows, skipped, date, cpu)


def batch(r, n):
    return next(b for b in r["batches"] if b["n"] == n)


def render(args, rows, skipped, date, cpu):
    lines = [
        f"Measured {date} on one {cpu}, one run, by `cedarx/scripts/bench_batch.py`",
        f"({args.secs} s per measurement, the first N of the case's requests, cycling when",
        "the case has fewer).",
        "",
        "**Batched authorization**, µs (ms where marked) per batch: the policies and the",
        "entities are loaded once, then N requests are authorized, each built from its four",
        "parts and its whole response computed. *Load* is the fastest loader of each side:",
        "cedar-policy, `PolicySet::from_str` or `PolicySet::decode` (protobuf), whichever is",
        "faster for the case, and `Entities::decode_unchecked`; cedarx,",
        "`UncheckedPolicySet::from_bytes_with` (the full artifact, with the load-time rewrites of",
        "`BYTECODE_DESIGN.md` §6.8, which the batches run on) and `UncheckedStore::from_protobuf`.",
        "*Total* is the load plus the batch.",
        "",
        "| case | policies | entities | load: cedar | load: cedarx | " +
        " | ".join(f"total, {n}: cedar | total, {n}: cedarx | cedar / cedarx" for n in SIZES) + " |",
        "|---|---:|---:|---:|---:|" + "---:|---:|---:|" * len(SIZES),
    ]
    for r in rows:
        cells = []
        for n in SIZES:
            b = batch(r, n)
            c, v = r["c_load"] + b["cedar"], r["v_load"] + b["vm"]
            cells += [us(c), us(v), ratio(c, v)]
        lines.append(f"| `{r['case']}` | {r['policies']} | {r['entities']} | {us(r['c_load'])} "
                     f"| {us(r['v_load'])} | " + " | ".join(cells) + " |")
    lines += [
        "",
        "**The batch alone**, ns per request (the batch time without the load, divided by",
        "N), and cedar-policy's time over cedarx's. The load is also split: cedar-policy's",
        "policies come from protobuf where marked (`pb`) and from text otherwise.",
        "",
        "| case | cedar, 10 | cedarx, 10 | cedar / cedarx | cedar, 100 | cedarx, 100 | cedar / cedarx | cedar, 1000 | cedarx, 1000 | cedar / cedarx | policies, cedar | entities, cedar | artifact, cedarx | entities, cedarx |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for r in rows:
        cells = []
        for n in SIZES:
            b = batch(r, n)
            cells += [f"{b['cedar'] / n:,.0f}", f"{b['vm'] / n:,.0f}", ratio(b["cedar"], b["vm"])]
        pol = us(min(r["c_pol_text"], r["c_pol_proto"])) + (" pb" if r["c_pol_from_proto"] else "")
        lines.append(f"| `{r['case']}` | " + " | ".join(cells) +
                     f" | {pol} | {us(r['c_ents'])} | {us(r['v_art'])} | {us(r['v_ents'])} |")
    if skipped:
        lines += ["", "Not run:", ""] + [f"- `{s.split(': ', 1)[0]}`: {s.split(': ', 1)[1]}" for s in skipped]
    table = "\n".join(lines)
    print(table)
    if args.write_design:
        text = DESIGN.read_text()
        a, b = text.index(BEGIN) + len(BEGIN), text.index(END)
        DESIGN.write_text(text[:a] + "\n" + table + "\n" + text[b:])
        print(f"wrote {DESIGN}", file=sys.stderr)


if __name__ == "__main__":
    main()
