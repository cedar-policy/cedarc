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

"""The memory tables of docs/DESIGN.md (§6.3).

    scripts/memory_table.py [--write-design] [--rows FILE]

Runs `cargo run --release --example memory` in `cedarx-integration/` (a counting
global allocator over `System`; see `examples/memory.rs`) on the cases of the
benchmark (`examples/bench.rs`: the fixtures under `benches/`, the
differential fixtures, with the use cases of cedar-examples read from `$CEDAR_EXAMPLES`, and
the cedar-benchmarking tasks, `cbm/...`, read from `$CEDAR_BENCHMARKING_CORPUS`)
and prints the markdown tables: the live heap after loading, the high-water
mark during loading, and the allocations per authorization and per request. It then runs
`cargo run --release --example validate_memory` there (`cedarx-integration/examples/validate_memory.rs`)
and adds the table of the memory of validation: cedar-policy's `Validator` against `cedarc`'s
compile, in one process under the same counting allocator.
`--write-design` also replaces the tables between the `memory-table` markers of
DESIGN.md and writes the rows to `docs/figures/memory-rows.json` (or to
`$MEM_ROWS`), which `memory_chart.py` draws; `--rows FILE` renders saved rows
again without running.
"""
import argparse
import datetime
import json
import os
import platform
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
INTEGRATION = ROOT / "cedarx-integration"
DESIGN = ROOT / "docs" / "DESIGN.md"
ROWS = ROOT / "docs" / "figures" / "memory-rows.json"
BEGIN, END = "<!-- memory-table:begin -->", "<!-- memory-table:end -->"


def size(b):
    """Bytes, three significant digits, KB = 1000 bytes."""
    if b is None:
        return ""
    if b >= 1e6:
        return f"{b / 1e6:.3g} MB"
    if b >= 1e3:
        return f"{b / 1e3:.3g} KB"
    return f"{b:.0f} B"


def count(x):
    if x == 0:
        return "0"
    if x >= 100:
        return f"{x:.0f}"
    if x >= 10:
        return f"{x:.1f}"
    return f"{x:.2f}"


def ratio(a, b):
    return f"{a / b:.1f}×" if a and b else ""


def cpu():
    try:
        for l in Path("/proc/cpuinfo").read_text().splitlines():
            if l.startswith("model name"):
                return l.split(":", 1)[1].strip()
    except OSError:
        pass
    return platform.processor()


def run():
    with tempfile.TemporaryDirectory() as tmp:
        js = Path(tmp) / "memory.json"
        env = dict(os.environ, MEM_JSON=str(js))
        out = subprocess.run(
            ["cargo", "run", "--offline", "--release", "--example", "memory"],
            cwd=INTEGRATION, env=env, capture_output=True, text=True, check=True).stdout
        if "selftest: ok" not in out:
            sys.exit("the allocator self-test did not run")
        skipped = [l[len("skipped "):] for l in out.splitlines() if l.startswith("skipped ")]
        rows = [json.loads(l) for l in js.read_text().splitlines() if l.strip()]
        vjs = Path(tmp) / "validate_memory.json"
        out = subprocess.run(
            ["cargo", "run", "--offline", "--release", "--example", "validate_memory"],
            cwd=INTEGRATION, env=dict(os.environ, VALMEM_JSON=str(vjs)),
            capture_output=True, text=True, check=True).stdout
        if "selftest: ok" not in out:
            sys.exit("the allocator self-test of validate_memory did not run")
        val = {r["case"]: r for r in (json.loads(l) for l in vjs.read_text().splitlines() if l.strip())}
        for r in rows:
            v = val.pop(r["case"], None)
            if v:
                r.update({k: x for k, x in v.items() if k not in ("case", "policies", "residual")})
                r["val_residual"] = v["residual"]
        if val:
            sys.exit(f"validate_memory ran cases that memory did not: {sorted(val)}")
        vskipped = [l[len("skipped "):] for l in out.splitlines() if l.startswith("skipped ")]
        skipped += [f"{s} (validation only)" for s in vskipped
                    if s.split(":")[0] not in {x.split(":")[0] for x in skipped}
                    and s.split(":")[0] in {r["case"] for r in rows}]
    return rows, skipped


def check(rows):
    """The checks the prose relies on; exits on a failure."""
    bad = [r["case"] for r in rows if r["residual"] != 0]
    if bad:
        sys.exit(f"live heap not back to its start after a drop: {bad}")
    bad = [r["case"] for r in rows if r.get("val_residual", 0) != 0]
    if bad:
        sys.exit(f"validation: live heap not back to its start after a drop: {bad}")


def store_same(rows):
    return all(r["v_ent_json_live"] == r["v_ent_proto_live"] for r in rows)


def render(rows, skipped, date, cpu_name):
    out = [f"Measured {date} on one {cpu_name}, one run, by `cedarx/scripts/memory_table.py` "
           f"(at most 10000 requests per case). Sizes in bytes, KB and MB of 1000 bytes.", ""]
    same = store_same(rows)

    out += ["**Live heap after loading**: the live bytes of the loaded structure, the "
            "input bytes not counted. Policies: cedar-policy's `PolicySet` from the text "
            "(`from_str`) and from protobuf (`decode`), cedarx's `UncheckedPolicySet::from_bytes` on the "
            "full and the decision artifact. Entities, with no schema: cedar-policy's `Entities` "
            "from JSON (`from_json_str`) and protobuf (`decode`), cedarx's `UncheckedStore` "
            + ("(`UncheckedStore::from_json` and `UncheckedStore::from_protobuf` leave the same live bytes on every case). "
               if same else "from JSON and from protobuf. ")
            + "The schema: cedar-policy's `Schema` from protobuf (`decode`) and cedarx's `CompiledSchema::from_bytes` on the `.cesc`. *With validation*: cedar-policy's `Schema` (`decode`), `PolicySet` (`decode`) and "
            "`Entities` validated with the schema (`decode_unchecked`, then `from_entities`), "
            "against cedarx's `PolicySet::from_bytes` (full artifact and `.cesc`) and the "
            "checked store (`UncheckedStore::from_protobuf`, then `PolicySet::check_store`). For reference, the size "
            "of the full artifact and the number of instructions of its program, which cedarx "
            f"holds as one `Op` of {rows[0]['op_size']} bytes and one `u32` stack height each.", ""]
    ent_cols = (["store (cedarx)"] if same else ["store, JSON (cedarx)", "store, protobuf (cedarx)"])
    hdr = (["case", "policies", "full artifact", "instructions (full)", "text (cedar)",
            "protobuf (cedar)", "full (cedarx)",
            "decision (cedarx)", "text / full", "entities", "JSON (cedar)", "protobuf (cedar)"]
           + ent_cols + ["protobuf / store", "schema (cedar)", "compiled schema (cedarx)",
                         "validated (cedar)", "validated (cedarx)",
                         "cedar / cedarx, validated"])
    out += ["| " + " | ".join(hdr) + " |", "|---|" + "---:|" * (len(hdr) - 1)]
    for r in rows:
        ent = ([size(r["v_ent_proto_live"])] if same
               else [size(r["v_ent_json_live"]), size(r["v_ent_proto_live"])])
        cells = [f"`{r['case']}`", str(r["policies"]), size(r["artifact_bytes"]),
                 str(r["full_ops"]), size(r["c_pol_text_live"]),
                 size(r["c_pol_proto_live"]), size(r["v_full_live"]), size(r["v_dec_live"]),
                 ratio(r["c_pol_text_live"], r["v_full_live"]), str(r["entities"]),
                 size(r["c_ent_json_live"]), size(r["c_ent_proto_live"])] + ent + [
                 ratio(r["c_ent_proto_live"], r["v_ent_proto_live"]),
                 size(r["c_schema_proto_live"]), size(r["v_cschema_live"]),
                 size(r["c_valid_live"]), size(r["v_valid_live"]),
                 ratio(r["c_valid_live"], r["v_valid_live"])]
        out.append("| " + " | ".join(cells) + " |")
    out.append("")

    out += ["**High-water mark during loading**: the largest live heap during the load, "
            "above the live heap before it (the input not counted), for the loads of the table "
            "above.", ""]
    hdr = ["case", "text (cedar)", "protobuf (cedar)", "full (cedarx)", "decision (cedarx)",
           "text / full", "JSON (cedar)", "protobuf (cedar)", "store, JSON (cedarx)",
           "store, protobuf (cedarx)", "protobuf (cedar) / store, protobuf", "validated (cedar)",
           "validated (cedarx)", "cedar / cedarx, validated"]
    out += ["| " + " | ".join(hdr) + " |", "|---|" + "---:|" * (len(hdr) - 1)]
    for r in rows:
        cells = [f"`{r['case']}`", size(r["c_pol_text_peak"]), size(r["c_pol_proto_peak"]),
                 size(r["v_full_peak"]), size(r["v_dec_peak"]),
                 ratio(r["c_pol_text_peak"], r["v_full_peak"]),
                 size(r["c_ent_json_peak"]), size(r["c_ent_proto_peak"]),
                 size(r["v_ent_json_peak"]), size(r["v_ent_proto_peak"]),
                 ratio(r["c_ent_proto_peak"], r["v_ent_proto_peak"]),
                 size(r["c_valid_peak"]), size(r["v_valid_peak"]),
                 ratio(r["c_valid_peak"], r["v_valid_peak"])]
        out.append("| " + " | ".join(cells) + " |")
    out.append("")

    out += ["**Per authorization and per request**, on the loaded policies and store, over the "
            "requests of the per-request table (each pass cycles once through them). *allocs* "
            "and *bytes* are the allocations and the allocated bytes per request in the second "
            "pass (a `realloc` is one allocation of its new size); *peak* is the high-water mark "
            "of the first pass above the loaded state, which includes the per-thread state the "
            "pass creates (cedarx: the `Vm`; the `UncheckedSession` with its `Vm` and loaded request). "
            "cedar-policy: `Authorizer::is_authorized`; cedarx: `UncheckedPolicySet::is_authorized` "
            "(full), `is_authorized_into` with a reused `Response` (into), `UncheckedSession::is_authorized` "
            "(packs the request too) and `UncheckedPolicySet::decide` (decision), on requests packed "
            "beforehand except for the session. *Request*: the mean live bytes of one request "
            "built by `Request::new` with no schema, from clones of its parts (which share their "
            "heap parts through `Arc`s), the bytes `Request::new` with the schema allocates, and "
            "the live bytes of `LoadedRequest::new`.", ""]
    hdr = ["case", "cedar allocs", "cedar bytes", "cedar peak", "full allocs", "full bytes",
           "full peak", "into allocs", "session allocs", "session bytes", "session peak",
           "decision allocs", "decision peak", "request (cedar)", "request with schema, allocated (cedar)",
           "loaded request (cedarx)"]
    out += ["| " + " | ".join(hdr) + " |", "|---|" + "---:|" * (len(hdr) - 1)]
    for r in rows:
        cells = [f"`{r['case']}`", count(r["cedar_allocs"]), size(r["cedar_bytes"]),
                 size(r["cedar_peak1"]), count(r["full_allocs"]), size(r["full_bytes"]),
                 size(r["full_peak1"]), count(r["full_into_allocs"]),
                 count(r["session_allocs"]), size(r["session_bytes"]), size(r["session_peak1"]),
                 count(r["decide_allocs"]), size(r["decide_peak1"]),
                 size(r["c_req_live"]), size(r["c_req_schema_bytes"]), size(r["v_pack_live"])]
        out.append("| " + " | ".join(cells) + " |")
    vrows = [r for r in rows if "c_validator_live" in r]
    if vrows:
        out += ["", "**Validation (offline)**: the heap bytes of checking the policies against the schema, "
                "both sides in one process under the same counting allocator "
                "(`cedarx-integration/examples/validate_memory.rs`; every measurement runs once before the measured "
                "run and the live heap is checked to return to its start). cedar-policy: `Validator::new` "
                "on the parsed schema (live bytes of the `Validator`), then `Validator::validate` in strict "
                "mode (high-water mark above the live heap before the call). cedarc: what the `cedarc` tool "
                "does at compile time, from the protobuf that `cedarc` reads: `decode_pb` and `from_ast` "
                "(cedar-policy's schema and policy set decoded, then converted to the compiler's types; "
                "*input*), then `compile_policy_set_encoded` for the full program on that input (*compile*: it "
                "validates, types and compiles the policies, so it does more than `validate`), and "
                "the two as one measurement (*total*). *compile / validate* divides the compile "
                "high-water mark by the `Validator`'s live bytes plus the `validate` high-water mark, the "
                "most cedar-policy holds while it validates. *compiled schema*: the live bytes of "
                "`compile_schema`. cedarc runs as a separate process under jemalloc; its resident set is "
                "not measured here.", ""]
        hdr = ["case", "policies", "Validator (cedar), live", "validate (cedar), peak",
               "input (cedarc), live", "input (cedarc), peak", "compile (cedarc), peak",
               "total (cedarc), peak", "compile / validate", "compiled schema (cedarc), live"]
        out += ["| " + " | ".join(hdr) + " |", "|---|" + "---:|" * (len(hdr) - 1)]
        for r in vrows:
            cells = [f"`{r['case']}`", str(r["policies"]), size(r["c_validator_live"]),
                     size(r["c_validate_peak"]), size(r["v_input_live"]), size(r["v_input_peak"]),
                     size(r["v_compile_peak"]), size(r["v_total_peak"]),
                     ratio(r["v_compile_peak"], r["c_validator_live"] + r["c_validate_peak"]),
                     size(r["v_schema_live"])]
            out.append("| " + " | ".join(cells) + " |")
    if skipped:
        out += ["", "Skipped: " + "; ".join(skipped) + "."]
    return "\n".join(out)


def summary(rows):
    """Ranges and medians the observations quote, printed for checking."""
    def rng(name, f):
        v = sorted((f(r), r["case"]) for r in rows)
        print(f"{name}: {v[0][0]:.3g} ({v[0][1]}) .. {v[-1][0]:.3g} ({v[-1][1]}), "
              f"median {statistics.median(x for x, _ in v):.3g}")
    rng("live, text / full", lambda r: r["c_pol_text_live"] / r["v_full_live"])
    rng("live, protobuf / full", lambda r: r["c_pol_proto_live"] / r["v_full_live"])
    rng("live, decision / full", lambda r: r["v_dec_live"] / r["v_full_live"])
    rng("live, full / artifact", lambda r: r["v_full_live"] / r["artifact_bytes"])
    rng("live, instructions and heights / full",
        lambda r: r["full_ops"] * (r["op_size"] + 4) / r["v_full_live"])
    rng("live, json / store", lambda r: r["c_ent_json_live"] / r["v_ent_proto_live"])
    rng("live, proto / store", lambda r: r["c_ent_proto_live"] / r["v_ent_proto_live"])
    rng("live, validated", lambda r: r["c_valid_live"] / r["v_valid_live"])
    rng("peak, text / full", lambda r: r["c_pol_text_peak"] / r["v_full_peak"])
    rng("peak, proto / full", lambda r: r["c_pol_proto_peak"] / r["v_full_peak"])
    rng("peak, proto / proto", lambda r: r["c_ent_proto_peak"] / r["v_ent_proto_peak"])
    rng("peak, json / json", lambda r: r["c_ent_json_peak"] / r["v_ent_json_peak"])
    rng("peak, validated", lambda r: r["c_valid_peak"] / r["v_valid_peak"])
    rng("cedar bytes/req", lambda r: r["cedar_bytes"])
    rng("cedar allocs/req", lambda r: r["cedar_allocs"])
    rng("full bytes/req", lambda r: r["full_bytes"])
    rng("full allocs/req", lambda r: r["full_allocs"])
    rng("full peak1", lambda r: r["full_peak1"])
    rng("into allocs/req", lambda r: r["full_into_allocs"])
    rng("session allocs/req", lambda r: r["session_allocs"])
    rng("decide allocs/req", lambda r: r["decide_allocs"])
    rng("pack live", lambda r: r["v_pack_live"])
    rng("cedar schema / cesc", lambda r: r["c_schema_proto_live"] / r["v_cschema_live"])
    rng("live, cedar text / protobuf", lambda r: r["c_pol_text_live"] / r["c_pol_proto_live"])
    rng("cedar peak authz", lambda r: r["cedar_peak1"])
    rng("cedar bytes / full bytes", lambda r: r["cedar_bytes"] / max(r["full_bytes"], 0.01))
    rng("session peak", lambda r: r["session_peak1"])
    rng("decide peak", lambda r: r["decide_peak1"])
    rng("cedar req with schema", lambda r: r["c_req_schema_bytes"])
    vr = [r for r in rows if "c_validator_live" in r]
    if vr:
        def vrng(name, f):
            v = sorted((f(r), r["case"]) for r in vr)
            print(f"{name}: {v[0][0]:.3g} ({v[0][1]}) .. {v[-1][0]:.3g} ({v[-1][1]}), "
                  f"median {statistics.median(x for x, _ in v):.3g}")
        vrng("validation, compile peak / (Validator live + validate peak)",
             lambda r: r["v_compile_peak"] / (r["c_validator_live"] + r["c_validate_peak"]))
        vrng("validation, total peak / (Validator live + validate peak)",
             lambda r: r["v_total_peak"] / (r["c_validator_live"] + r["c_validate_peak"]))
        vrng("validation, cedar validate peak", lambda r: r["c_validate_peak"])
        vrng("validation, cedarc compile peak", lambda r: r["v_compile_peak"])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write-design", action="store_true")
    ap.add_argument("--rows", help="render saved rows instead of running")
    args = ap.parse_args()
    if args.rows:
        saved = json.loads(Path(args.rows).read_text())
        rows, skipped, date, cpu_name = saved["rows"], saved["skipped"], saved["date"], saved["cpu"]
    else:
        rows, skipped = run()
        date, cpu_name = datetime.date.today().isoformat(), cpu()
        dest = os.environ.get("MEM_ROWS") or (ROWS if args.write_design else None)
        if dest:
            Path(dest).write_text(json.dumps(
                {"date": date, "cpu": cpu_name, "rows": rows, "skipped": skipped}, indent=1) + "\n")
    check(rows)
    table = render(rows, skipped, date, cpu_name)
    print(table)
    summary(rows)
    if args.write_design:
        text = DESIGN.read_text()
        a, b = text.index(BEGIN), text.index(END)
        DESIGN.write_text(text[:a + len(BEGIN)] + "\n" + table + "\n" + text[b:])


if __name__ == "__main__":
    main()
