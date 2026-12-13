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

"""The performance table of docs/DESIGN.md (§6).

    scripts/bench_table.py [--secs S] [--lean-ms M] [--write-design] [--rows FILE]

Runs, on the same requests:

* the Rust bench (`cargo run --release --example bench`):
  `UncheckedPolicySet::is_authorized` (the full program, `cedarc --full`),
  `UncheckedPolicySet::decide` (the decision program, `cedarc --decision`) and
  `cedar_policy::Authorizer::is_authorized`, S seconds per
  measurement (default 0.3), over at most 10000 requests per case;
* in the same Rust bench, the loading costs on both sides as in production (no
  schema, no request validation): cedar-policy's policy parse and protobuf
  policy decode against the VM's decode of the full artifact, request construction, and the offline costs (the schema
  parse, cedar-policy's validator, `cedarc`'s compile time); and the entities
  from JSON and from protobuf, by cedar-policy and by the VM's own loaders;
* `cedarx-spec --summary` on the two artifacts and the first 100 requests of each case
  that the Rust bench writes (`BENCH_DUMP`): `isAuthorizedP` (full),
  `decideP` (decision) and `Cedar.Spec.isAuthorized` (spec), M ms per
  measurement (default 300).

Every authorization measurement, on both sides, also has its median and 99th
percentile (p50, p99) over calls timed one by one, and so has a cold start
timed end to end (load the policies, the entities and one request, and
authorize it) on each of its five paths; they are the percentile tables.

The cases are those of the Rust bench: the six synthetic fixtures, the
differential fixtures (`benches/` and the use cases of cedar-examples, read from
`$CEDAR_EXAMPLES`) and the cedar-benchmarking tasks (`cbm/...`, read from
`$CEDAR_BENCHMARKING_CORPUS`, the `corpus/` directory of cedar-spec).
Prints a markdown table; `--write-design` also replaces the table between the
`bench-table` markers of DESIGN.md and writes the measured rows as JSON to
`docs/figures/bench-rows.json` (or to `$BENCH_ROWS` if set; without
`--write-design`, only to `$BENCH_ROWS`). The rows are kept to check the prose
against them and to draw the charts (`bench_chart.py` reads that file by
default); `--rows path` renders them again without running. Needs
`lake build cedarx-spec` in spec/ first.
"""
import argparse
import datetime
import json
import os
import platform
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
INTEGRATION = ROOT / "cedarx-integration"
SPEC = ROOT / "spec"
CEDARX_SPEC = SPEC / ".lake/build/bin/cedarx-spec"
DESIGN = ROOT / "docs" / "DESIGN.md"
ROWS = ROOT / "docs" / "figures" / "bench-rows.json"
BEGIN, END = "<!-- bench-table:begin -->", "<!-- bench-table:end -->"


def fmt(ns):
    if ns is None:
        return ""
    if ns >= 1e7:
        return f"{ns / 1e6:.1f} M"
    if ns >= 1e6:
        return f"{ns / 1e6:.2f} M"
    if ns >= 1e4:
        return f"{ns / 1e3:.1f} k"
    return f"{ns:.0f}"


def ratio(a, b):
    return f"{a / b:.1f}×" if a and b else ""


def us(ns):
    """Microseconds, from nanoseconds."""
    if ns is None:
        return ""
    u = ns / 1e3
    if u >= 1e4:
        return f"{u / 1e3:.1f} ms"
    if u >= 100:
        return f"{u:.0f}"
    if u >= 10:
        return f"{u:.1f}"
    return f"{u:.2f}"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--secs", default="0.3")
    ap.add_argument("--lean-ms", default="300")
    ap.add_argument("--write-design", action="store_true")
    ap.add_argument("--rows", help="render the rows a run wrote with BENCH_ROWS instead of running")
    args = ap.parse_args()
    if args.rows:
        saved = json.loads(Path(args.rows).read_text())
        args.secs, args.lean_ms = saved["secs"], saved["lean_ms"]
        render(args, saved["rows"], saved["skipped"], saved["date"], saved["cpu"])
        return
    if not CEDARX_SPEC.exists():
        sys.exit(f"{CEDARX_SPEC} not found; run `lake build cedarx-spec` in {SPEC}")
    with tempfile.TemporaryDirectory() as tmp:
        dump, js = Path(tmp) / "dump", Path(tmp) / "bench.json"
        env = dict(os.environ, BENCH_DUMP=str(dump), BENCH_JSON=str(js))
        out = subprocess.run(
            ["cargo", "run", "--offline", "--release",
             "--example", "bench", "--", args.secs],
            cwd=INTEGRATION, env=env, capture_output=True, text=True, check=True).stdout
        skipped = [l[len("skipped "):] for l in out.splitlines() if l.startswith("skipped ")]
        rows = [json.loads(l) for l in js.read_text().splitlines() if l.strip()]
        for r in rows:
            d = dump / r["case"].replace("/", "_")
            reqs = sorted(str(p) for p in (d / "requests").glob("*.pb"))
            res = subprocess.run(
                [str(CEDARX_SPEC), "--summary", r["case"], args.lean_ms, str(d / "full.cepa"),
                 str(d / "decision.cepa"), *reqs],
                capture_output=True, text=True)
            m = re.search(r"^summary \S+ (\d+) (\d+) (\d+) (\d+) (\w+)((?: \d+){6})$", res.stdout, re.M)
            if not m or m.group(5) != "true":
                sys.exit(f"cedarx-spec on {r['case']}: {res.stdout}{res.stderr}")
            r["lean_reqs"], r["lean_full"], r["lean_dec"], r["lean_spec"] = map(int, m.groups()[:4])
            pct = list(map(int, m.group(6).split()))
            for k, (a, b) in zip(("lean_full", "lean_dec", "lean_spec"), zip(pct[0::2], pct[1::2])):
                r[k + "_p50"], r[k + "_p99"] = a, b
    date = datetime.date.today().isoformat()
    cpu = platform.machine()
    try:
        cpu = next(l.split(":", 1)[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name"))
    except (OSError, StopIteration):
        pass
    dest = os.environ.get("BENCH_ROWS") or (ROWS if args.write_design else None)
    if dest:
        Path(dest).write_text(json.dumps(
            {"rows": rows, "skipped": skipped, "date": date, "cpu": cpu,
             "secs": args.secs, "lean_ms": args.lean_ms}, indent=1) + "\n")
    render(args, rows, skipped, date, cpu)


def render(args, rows, skipped, date, cpu):
    lines = [
        f"Measured {date} on one {cpu}, one run, by `cedarx/scripts/bench_table.py`",
        f"(Rust: {args.secs} s per measurement, at most 10000 requests per case; Lean:",
        f"{args.lean_ms} ms per measurement, the first 100 of the same requests).",
        "",
        "**Authorization**, mean ns per request: each measurement cycles through the",
        "case's requests and divides the elapsed time by the number of calls. \"Full\"",
        "computes the whole response, \"decision\" is `compileDecision`'s program;",
        "cedar-policy computes the whole response. The Rust sets are loaded by",
        "`UncheckedPolicySet::from_bytes`, without the load-time rewrites (`BYTECODE_DESIGN.md` §6.8);",
        "§6.1 runs the batches with them.",
        "",
        "| case | policies | requests | Lean full | Lean decision | Lean spec | Rust full | Rust decision | full / decision (Rust) | cedar-policy | cedar-policy / Rust full |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for r in rows:
        nreq = f"{r['requests']}" if r["requests"] == r["lean_reqs"] else f"{r['requests']} ({r['lean_reqs']})"
        lines.append(
            f"| `{r['case']}` | {r['policies']} | {nreq} | {fmt(r['lean_full'])} | {fmt(r['lean_dec'])} "
            f"| {fmt(r['lean_spec'])} | {fmt(r['authorize'])} | {fmt(r['decide'])} "
            f"| {ratio(r['authorize'], r['decide'])} | {fmt(r['cedar'])} | {ratio(r['cedar'], r['authorize'])} |")
    lines += [
        "",
        "**Loading policies and requests**, µs (ms where marked), as in production: no",
        "schema at authorization time and no request validation, on either side. The",
        "policies are Cedar text (cedar-policy, `PolicySet::from_str`), cedar-policy's",
        "protobuf encoding (`PolicySet::decode`, which also checks the decoded set), or",
        "the full artifact (the VM, `UncheckedPolicySet::from_bytes`: decode and verify;",
        "`cedarc --full`). A request is",
        "`Request::new` with no schema (cedar-policy) or `PackedRequest::new` (the",
        "VM), mean over the requests; also `Request::new` with the schema, which",
        "checks the request against it. *Offline* are the schema parse, cedar-policy's",
        "validator, and `cedarc --full` (`cedarc::compile`, called in process: converts, types and compiles).",
        "",
        "| case | policies (cedar) | policies, protobuf (cedar) | artifact (VM) | request (cedar) | request with schema (cedar) | pack (VM) | offline: schema | offline: validate | offline: cedarc |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for r in rows:
        lines.append(
            f"| `{r['case']}` | {us(r['c_policies'])} | {us(r['c_policies_proto'])} | {us(r['v_artifact'])} "
            f"| {us(r['c_request'])} | {us(r['c_request_schema'])} | {us(r['v_pack'])} | {us(r['schema'])} "
            f"| {us(r['c_validate'])} | {r['compile_ms']:.1f} ms |")
    lines += [
        "",
        "**Loading entities**, µs (ms where marked). The same entities",
        "in two encodings, both written by cedar-policy from the case's entities (so",
        "they hold the action entities, and every entity lists all its ancestors, not",
        "only its parents): JSON (`Entities::write_to_json`) and protobuf",
        "(`Entities::encode`). JSON: cedar-policy's `Entities::from_json_str` with no",
        "schema, and with the schema (the validated path, which also checks the",
        "entities against it); the VM",
        "through cedar-policy (that parse, then `store`: conversion, packing, index);",
        "the VM's own parser, `UncheckedStore::from_json`. Protobuf: cedar-policy's",
        "`Entities::decode`, which computes and checks the transitive closure, and",
        "`decode_unchecked`, which takes the ancestors as given; the VM's",
        "`UncheckedStore::from_protobuf`. The VM's loaders always compute the closure",
        "(`build_index`). The bench checks that both loaders build the same store as",
        "`store`, byte for byte. *Cold* is loading the policies, the entities and one",
        "request, and authorizing it: cedar-policy against the VM with its own",
        "loader (`authorize`, the full program), for each encoding; *all protobuf* is",
        "cedar-policy with the policies from protobuf too, against the VM from protobuf.",
        "",
        "| case | entities | JSON bytes | protobuf bytes | JSON: cedar | JSON with schema: cedar | JSON: VM via cedar | JSON: VM | protobuf: cedar | protobuf: cedar unchecked | protobuf: VM | cold, JSON: cedar | cold, JSON: VM | cedar / VM | cold, protobuf: cedar | cold, protobuf: VM | cedar / VM | cold, all protobuf: cedar | cedar / VM |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for r in rows:
        rest_c = r["c_policies"] + r["c_request"] + r["cedar"]
        rest_v = r["v_artifact"] + r["v_pack"] + r["authorize"]
        cj, vj = rest_c + r["c_entities"], rest_v + r["v_json"]
        cp, vp = rest_c + r["c_proto"], rest_v + r["v_proto"]
        ca = cp - r["c_policies"] + r["c_policies_proto"]
        lines.append(
            f"| `{r['case']}` | {r['entities']} | {r['json_bytes']} | {r['proto_bytes']} "
            f"| {us(r['c_entities'])} | {us(r['c_entities_schema'])} | {us(r['c_entities'] + r['v_store'])} | {us(r['v_json'])} "
            f"| {us(r['c_proto'])} | {us(r['c_proto_unchecked'])} | {us(r['v_proto'])} "
            f"| {us(cj)} | {us(vj)} | {ratio(cj, vj)} | {us(cp)} | {us(vp)} | {ratio(cp, vp)} "
            f"| {us(ca)} | {ratio(ca, vp)} |")
    if all("authorize_p50" in r and "lean_full_p50" in r for r in rows):
        def pq(r, k):
            return f"{fmt(r[k + '_p50'])} / {fmt(r[k + '_p99'])}"
        lines += [
            "",
            "**Authorization percentiles**, ns per request, p50 / p99: the median and the",
            "99th percentile of single calls, timed one by one (Rust: at least 100 calls",
            "and the time of a measurement, less the median cost of timing an empty",
            "call; Lean: `IO.monoNanosNow` around each call). The calls cycle through the",
            "case's requests, so the spread includes the differences between requests.",
            "Single Rust calls are timed to about 10 ns on this machine, so p50 and p99",
            "below 100 ns are coarse.",
            "",
            "| case | Lean full | Lean decision | Lean spec | Rust full | Rust decision | Rust session | cedar-policy |",
            "|---|---:|---:|---:|---:|---:|---:|---:|",
        ]
        for r in rows:
            lines.append(
                f"| `{r['case']}` | {pq(r, 'lean_full')} | {pq(r, 'lean_dec')} | {pq(r, 'lean_spec')} "
                f"| {pq(r, 'authorize')} | {pq(r, 'decide')} | {pq(r, 'session')} | {pq(r, 'cedar')} |")
        def cq(r, k):
            return f"{us(r[k + '_p50'])} / {us(r[k + '_p99'])}"
        lines += [
            "",
            "**Cold start percentiles**, µs (ms where marked), p50 / p99: load the",
            "policies, the entities and one request, and authorize it, timed end to end",
            "(at least 100 runs), with no schema, on the paths of the cold columns above:",
            "cedar-policy from JSON, from protobuf entities, and with the policies from",
            "protobuf too; the VM from JSON (`UncheckedStore::from_json`) and from protobuf",
            "(`UncheckedStore::from_protobuf`). *Mean* is the mean of the same runs, which is not",
            "the sum of the separate means of the loading table.",
            "",
            "| case | cedar JSON | cedar protobuf | cedar all protobuf | VM JSON | VM protobuf | mean, VM JSON | mean, VM protobuf |",
            "|---|---:|---:|---:|---:|---:|---:|---:|",
        ]
        for r in rows:
            lines.append(
                f"| `{r['case']}` | {cq(r, 'cold_c_json')} | {cq(r, 'cold_c_proto')} | {cq(r, 'cold_c_allproto')} "
                f"| {cq(r, 'cold_v_json')} | {cq(r, 'cold_v_proto')} | {us(r['cold_v_json_mean'])} | {us(r['cold_v_proto_mean'])} |")
    if all("val_v_compiled_schema" in r and "cold_v_valid_mean" in r for r in rows):
        lines += [
            "",
            "**With validation**, µs, except the authorization columns in ns per request:",
            "the inputs checked against the schema, from protobuf. cedar-policy parses the",
            "schema from text (`Schema::from_cedarschema_str`) or decodes it from protobuf",
            "(`Schema::decode`), decodes the entities without the closure check and",
            "validates them with the schema (`Entities::from_entities`), and builds each",
            "request with the schema (`Request::new`). cedarx decodes the compiled schema",
            "(`CompiledSchema::from_bytes`, `cedarc --schema`), checks the store once",
            "(`CompiledSchema::check_store`, on a store that has its action entities, so",
            "without `add_actions`, which costs one index lookup per action here) and",
            "each packed request (`check_packed`). *Authorization*",
            "is one request on the loaded, validated store: cedar-policy builds the",
            "request with the schema (validated) or without, then authorizes;",
            "`PolicySet` repacks the request into a reused buffer, checks it and",
            "runs the full (decision) program. *Cold* is the mean of end-to-end runs",
            "(at least 100): the schema (cedar-policy: the faster of text and protobuf;",
            "cedarx: the compiled schema), the policies and the entities from protobuf, one",
            "request, the checks, and authorization (the full program).",
            "",
            "| case | schema, text (cedar) | schema, protobuf (cedar) | compiled schema (VM) | entities with schema (cedar) | check store (VM) | check request (VM) | authorization, validated (cedar) | authorization, not validated (cedar) | authorization, checked full (VM) | authorization, checked decision (VM) | cedar validated / VM checked full | cold, validated (cedar) | cold, checked (VM) | cedar / VM |",
            "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
        ]
        for r in rows:
            lines.append(
                f"| `{r['case']}` | {us(r['val_c_schema'])} | {us(r['val_c_schema_proto'])} | {us(r['val_v_compiled_schema'])} "
                f"| {us(r['val_c_entities'])} | {us(r['val_v_check_store'])} | {us(r['val_v_check_request'])} "
                f"| {fmt(r['val_authz_c'])} | {fmt(r['val_authz_c_none'])} | {fmt(r['val_authz_v'])} | {fmt(r['val_authz_v_dec'])} "
                f"| {ratio(r['val_authz_c'], r['val_authz_v'])} "
                f"| {us(r['cold_c_valid_mean'])} | {us(r['cold_v_valid_mean'])} | {ratio(r['cold_c_valid_mean'], r['cold_v_valid_mean'])} |")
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
