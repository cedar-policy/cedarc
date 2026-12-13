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

"""Charts of the performance numbers of docs/DESIGN.md (§6).

    scripts/bench_table.py --write-design
    scripts/bench_chart.py [ROWS] [OUT_DIR]

Reads the rows `bench_table.py` writes (the numbers of the §6 tables, one
measurement run; default ROWS: docs/figures/bench-rows.json) and writes PNG
files, each with a PDF of the same name, to OUT_DIR (default: docs/figures).
The times of the cases differ by up to six orders of magnitude, so each category
is drawn as two figures with all the cases in one panel (`chart_lib.py`):

* `<name>-ranked.png`: one row per case, from the slowest baseline to the
  fastest, one dot per system on the ratio baseline / system (log scale; right
  of the grey line is faster than the baseline), with the baseline's own value
  at the right of the row and the geometric mean of each ratio in the title.
* `<name>-scaling.png`: the time of each system against the baseline time of
  the same case, both log scale, with the lines of the same time and of 10, 100
  and 1000 times faster. It shows how the ratio changes with the scale of the case.

The categories (`<name>`), with cedar-policy as the baseline except where said:

* `bench-authz`: authorization alone, mean ns per request: cedarx (the Rust VM,
  full and decision-only programs), cedarx-spec (the Lean VM, both) and the
  Lean spec.
* `bench-authz-pct`: the same at the p50 and the p99 of single calls (two panels).
* `bench-cold`, `bench-cold-pct`: loading the policies and the entities and
  authorizing one request, timed end to end, no schema, baseline cedar-policy
  from JSON; the other paths are cedar-policy from protobuf entities and from
  all protobuf, and cedarx from JSON and from protobuf.
* `bench-validated-cold`: the same with the schema, the entities and the request
  validated, everything from protobuf, cedarx against cedar-policy.
* `bench-validated-authz`: one request on a store already loaded and validated,
  with the request built or packed and checked; the baseline is cedar-policy
  with validation.
* `bench-offline`: the schema parse and `cedarc` over cedar-policy's validator.
* `bench-cold-steps.png` and `bench-validated-steps.png`: the steps of the cold
  start, stacked, for six cases from the smallest to the largest (each step a
  separate mean).
"""

import json
import sys
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import Patch  # noqa: E402
from matplotlib.ticker import FuncFormatter, LogLocator  # noqa: E402

sys.path.insert(0, str(Path(__file__).resolve().parent))
from chart_lib import ranked, scatter  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
COLS = 3

plt.rcParams.update({"font.size": 10, "axes.titlesize": 10.5, "axes.labelsize": 9.5,
                     "xtick.labelsize": 9, "ytick.labelsize": 9.5})

# The steps of a cold start, and their color.
STEPS = [
    ("policies", "policies: parse or protobuf decode (cedar-policy) / artifact decode (cedarx)",
     "#4c72b0"),
    ("entities", "entities: parse or decode (cedar-policy) / store build (cedarx)", "#dd8452"),
    ("request", "request: Request::new (cedar-policy) / PackedRequest::new (cedarx)", "#55a868"),
    ("authz", "authorization (cedarx: full program)", "#c44e52"),
]

# The authorization measurements: label, key, color. The first is the reference.
MARKERS = {"authorize": "o", "decide": "D", "lean_full": "s", "lean_dec": "s", "lean_spec": "^"}

AUTHZ = [
    ("cedar-policy", "cedar", "#7f7f7f"),
    ("cedarx full", "authorize", "#c44e52"),
    ("cedarx decision", "decide", "#f08a8c"),
    ("cedarx-spec full", "lean_full", "#4c72b0"),
    ("cedarx-spec decision", "lean_dec", "#93b0dd"),
    ("Lean spec", "lean_spec", "#55a868"),
]

# The cold-start paths timed end to end: label, key, cedarx.
COLD_PCT = [
    ("cedar-policy JSON", "cold_c_json", False),
    ("cedar-policy protobuf", "cold_c_proto", False),
    ("cedar-policy all protobuf", "cold_c_allproto", False),
    ("cedarx JSON", "cold_v_json", True),
    ("cedarx protobuf", "cold_v_proto", True),
]

# The percentile figures: p50 bars and p99 whiskers, in colors that the step
# colors of `bench-cold.png` (blue, orange, green, red) do not use.
P50, P99 = "#2a9d8f", "#7b2d8b"

def paths(r):
    """The five paths of a cold start: label and ns per step."""
    return [
        ("cedar-policy\nJSON", False, {
            "policies": r["c_policies"], "entities": r["c_entities"],
            "request": r["c_request"], "authz": r["cedar"]}),
        ("cedar-policy\nprotobuf", False, {
            "policies": r["c_policies"], "entities": r["c_proto"],
            "request": r["c_request"], "authz": r["cedar"]}),
        ("cedar-policy\nall protobuf", False, {
            "policies": r["c_policies_proto"], "entities": r["c_proto"],
            "request": r["c_request"], "authz": r["cedar"]}),
        ("cedarx\nJSON", True, {
            "policies": r["v_artifact"], "entities": r["v_json"],
            "request": r["v_pack"], "authz": r["authorize"]}),
        ("cedarx\nprotobuf", True, {
            "policies": r["v_artifact"], "entities": r["v_proto"],
            "request": r["v_pack"], "authz": r["authorize"]}),
    ]


def unit(ns_max):
    """A unit for an axis whose largest value is `ns_max` ns."""
    if ns_max >= 1e6:
        return 1e6, "ms"
    if ns_max >= 1e3:
        return 1e3, "µs"
    return 1.0, "ns"


def human(ns):
    """`ns` with a unit and three significant digits."""
    for scale, u in ((1e9, "s"), (1e6, "ms"), (1e3, "µs")):
        if ns >= scale:
            return f"{ns / scale:.3g} {u}"
    return f"{ns:.3g} ns"


def plural(n, one, many):
    return f"{n} {one if n == 1 else many}"


def log_ns(ax):
    """Decade ticks on a log axis of nanoseconds, labeled with units."""
    ax.xaxis.set_major_locator(LogLocator(base=10, numticks=12))
    ax.xaxis.set_major_formatter(FuncFormatter(
        lambda v, _: "1 ns" if v == 1 else human(v).replace(".0 ", " ")))
    ax.xaxis.set_minor_formatter(FuncFormatter(lambda v, _: ""))


def times(x):
    return f"{x:.1f}×" if x >= 0.95 else f"{x:.2g}×"


def panels(n, w, h):
    nrows = (n + COLS - 1) // COLS
    fig, axes = plt.subplots(nrows, COLS, figsize=(w * COLS, h * nrows), squeeze=False)
    for ax in axes.flat[n:]:
        ax.axis("off")
    return fig, axes.flat


def title(ax, r, extra=""):
    ax.set_title(f"{r['case']}\n{plural(r['entities'], 'entity', 'entities')}, "
                 f"{plural(r['policies'], 'policy', 'policies')}{extra}")


def save(fig, path, **kw):
    """Write `path` (PNG) and the same figure as PDF next to it."""
    fig.savefig(path, dpi=110, **kw)
    fig.savefig(path.with_suffix(".pdf"), **kw)


def finish(fig, handles, suptitle, name, out):
    fig.legend(handles=handles, loc="lower center", ncol=len(handles), fontsize=10.5,
               frameon=False, bbox_to_anchor=(0.5, 0.0))
    fig.suptitle(suptitle, fontsize=13)
    fig.tight_layout(rect=(0, 0.025, 1, 0.975))
    p = out / name
    save(fig, p)
    plt.close(fig)
    return p


def cold(rows, out):
    fig, axes = panels(len(rows), 5.0, 4.0)
    for ax, r in zip(axes, rows):
        ps = paths(r)
        totals = [sum(v.values()) for _, _, v in ps]
        scale, u = unit(max(totals))
        for x, (label, vm, v) in enumerate(ps):
            bottom = 0.0
            for key, _, color in STEPS:
                h = v.get(key, 0.0) / scale
                if h > 0:
                    ax.bar(x, h, bottom=bottom, color=color, width=0.7,
                           edgecolor="black" if vm else "none", linewidth=0.8)
                    bottom += h
            ax.text(x, bottom, f"{bottom:.3g}", ha="center", va="bottom", fontsize=9)
        title(ax, r, f"\nspeedup (faster paths): {min(totals[:3]) / min(totals[3:]):.1f}×")
        ax.set_xticks(range(len(ps)))
        ax.set_xticklabels([p[0] for p in ps], fontsize=8)
        ax.set_ylabel(u)
        ax.set_ylim(0, max(totals) / scale * 1.15)
        ax.grid(axis="y", alpha=0.3)
    handles = [Patch(color=c, label=l) for _, l, c in STEPS]
    handles.append(Patch(facecolor="white", edgecolor="black", label="outlined: cedarx"))
    fig.legend(handles=handles, loc="lower center", ncol=2, fontsize=10, frameon=False,
               bbox_to_anchor=(0.5, 0.0))
    fig.suptitle("Cold start: load the policies, the entities and one request, then authorize it "
                 "(no schema; each step a separate mean)", fontsize=13)
    fig.tight_layout(rect=(0, 1.3 / fig.get_size_inches()[1], 1, 0.975))
    p = out / "bench-cold-steps.png"
    save(fig, p)
    plt.close(fig)
    return p


# The steps of a validated cold start, and their color; the second key is the
# part of the step that is cedarx's check, drawn hatched.
VSTEPS = [
    ("schema", "schema: Schema decode or parse (cedar-policy) / compiled schema decode (cedarx)",
     "#8172b2"),
    ("policies", "policies: PolicySet decode (cedar-policy) / artifact decode (cedarx)", "#4c72b0"),
    ("entities", "entities: decode and validate (cedar-policy) / store build, then check (cedarx)",
     "#dd8452"),
    ("request", "request: Request::new with the schema (cedar-policy) / pack, then check (cedarx)",
     "#55a868"),
    ("authz", "authorization (cedarx: full program)", "#c44e52"),
]


def vpaths(r):
    """The two validated cold starts: label, cedarx, ns per step, ns of the checks."""
    return [
        ("cedar-policy\nprotobuf, schema", False, {
            "schema": min(r["val_c_schema"], r["val_c_schema_proto"]),
            "policies": r["c_policies_proto"], "entities": r["val_c_entities"],
            "request": r["c_request_schema"], "authz": r["cedar"]}, {}),
        ("cedarx\nprotobuf, checked", True, {
            "schema": r["val_v_compiled_schema"], "policies": r["v_artifact"],
            "entities": r["v_proto"] + r["val_v_check_store"],
            "request": r["v_pack"] + r["val_v_check_request"], "authz": r["authorize"]},
         {"entities": r["val_v_check_store"], "request": r["val_v_check_request"]}),
    ]


def cold_validation(rows, out):
    rows = [r for r in rows if "val_v_compiled_schema" in r]
    fig, axes = panels(len(rows), 4.2, 4.0)
    for ax, r in zip(axes, rows):
        ps = vpaths(r)
        totals = [sum(v.values()) for _, _, v, _ in ps]
        scale, u = unit(max(totals))
        for x, (label, vm, v, chk) in enumerate(ps):
            bottom = 0.0
            for key, _, color in VSTEPS:
                h = v.get(key, 0.0) / scale
                if h <= 0:
                    continue
                c = chk.get(key, 0.0) / scale
                ax.bar(x, h - c, bottom=bottom, color=color, width=0.6,
                       edgecolor="black" if vm else "none", linewidth=0.8)
                if c > 0:
                    ax.bar(x, c, bottom=bottom + h - c, color=color, width=0.6, hatch="////",
                           edgecolor="black", linewidth=0.8)
                bottom += h
            ax.text(x, bottom, f"{bottom:.3g}", ha="center", va="bottom", fontsize=9)
        e2e = r["cold_c_valid_mean"] / r["cold_v_valid_mean"]
        title(ax, r, f"\nend to end: {human(r['cold_c_valid_mean'])} / "
                     f"{human(r['cold_v_valid_mean'])}, {e2e:.1f}×")
        ax.set_xticks(range(len(ps)))
        ax.set_xticklabels([p[0] for p in ps], fontsize=8.5)
        ax.set_ylabel(u)
        ax.set_ylim(0, max(totals) / scale * 1.15)
        ax.grid(axis="y", alpha=0.3)
    handles = [Patch(color=c, label=l) for _, l, c in VSTEPS]
    handles.append(Patch(facecolor="white", edgecolor="black", hatch="////",
                         label="hatched: cedarx's schema checks"))
    fig.legend(handles=handles, loc="lower center", ncol=2, fontsize=10, frameon=False,
               bbox_to_anchor=(0.5, 0.0))
    fig.suptitle("Cold start with validation: load the schema, the policies, the entities and one "
                 "request from protobuf, validate the entities and the request, then authorize "
                 "(each step a separate mean)", fontsize=13)
    # The legend: three rows of about 0.3 in, whatever the number of panels.
    h = fig.get_size_inches()[1]
    fig.tight_layout(rect=(0, 1.1 / h, 1, 1 - 0.45 / h))
    p = out / "bench-validated-steps.png"
    save(fig, p)
    plt.close(fig)
    return p


# The cases whose steps are drawn as stacked bars: from the smallest to the largest.
STEP_CASES = ["scope_eq", "doc_sharing", "large_context", "large_hierarchy", "tax_preparer",
              "cbm/oopsla/github"]

# The cases labeled on the scatters.
LABELS = {"scope_eq": (6, -12), "large_context": (-8, 10), "large_hierarchy": (6, -12),
          "doc_sharing": (8, -3), "ops": (6, 4), "tax_preparer": (10, -18),
          "cbm/oopsla/github": (6, -12),
          "k8s_authz": (8, 8)}


def system(label, fn, color, marker="o", edge=False, base=None, size=None):
    s = {"label": label, "fn": fn, "color": color, "marker": marker, "edge": edge}
    if base:
        s["base"] = base
    if size:
        s["size"] = size
    return s


def get(key):
    return lambda r: r.get(key)


def authz_panel(sfx, title):
    return {"title": title, "base": lambda r: r["cedar" + sfx], "base_label": "cedar-policy",
            "systems": [system(label, get(key + sfx), color, MARKERS[key], key == "authorize")
                        for label, key, color in AUTHZ[1:]]}


def cold_panel(sfx, title):
    base = lambda r: r["cold_c_json" + sfx]
    return {"title": title, "base": base, "base_label": "cedar-policy\nJSON",
            "systems": [
                system("cedar-policy, protobuf entities", get("cold_c_proto" + sfx), "#aaaaaa", "P"),
                system("cedar-policy, all protobuf", get("cold_c_allproto" + sfx), "#555555", "X"),
                system("cedarx, JSON", get("cold_v_json" + sfx), "#f08a8c", "D"),
                dict(system("cedarx, protobuf", get("cold_v_proto" + sfx), "#c44e52", "o", True), labelled=True)]}


def cold_valid_panel(sfx, title):
    return {"title": title, "base": lambda r: r["cold_c_valid" + sfx], "base_label": "cedar-policy",
            "systems": [system("cedarx, checked", get("cold_v_valid" + sfx), "#c44e52", "o", True)]}


def authz_valid_panel():
    return {"title": "mean per request", "base": lambda r: r["val_authz_c"],
            "base_label": "cedar-policy,\nvalidated",
            "systems": [
                system("cedar-policy, not validated", get("val_authz_c_none"), "#aaaaaa", "P"),
                system("cedarx full, checked", get("val_authz_v"), "#c44e52", "o", True),
                system("cedarx decision, checked", get("val_authz_v_dec"), "#f08a8c", "D"),
                system("cedarx full, not checked", get("session"), "#e8b4b5", "v")]}


def offline_panel():
    return {"title": "one run", "base": lambda r: r["c_validate"],
            "base_label": "cedar-policy\nvalidator",
            "systems": [
                system("schema parse", get("schema"), "#bbbbbb", "P"),
                system("cedarc (validate, type, compile; a process)",
                       lambda r: r["compile_ms"] * 1e6, "#4c72b0", "s")]}


def ranked_and_scaling(rows, out, name, title, panels, xlabel_ratio, ylabel):
    return [ranked(rows, panels, out, f"{name}-ranked.png", title + ": ratio over the baseline, "
                   "cases ranked by the baseline", xlabel_ratio, human),
            scatter(rows, panels, out, f"{name}-scaling.png", title + ": one dot per case; below "
                    "the line is faster than the baseline", "baseline, the scale of the case",
                    ylabel, human, LABELS)]


def charts(rows, out):
    xr = "ratio over the baseline (right of the grey line: faster)"
    ylab = "time of the system"
    written = []
    written += ranked_and_scaling(rows, out, "bench-authz", "Authorization, mean time per request",
                                  [authz_panel("", "mean")], xr, ylab)
    if all("authorize_p50" in r and "lean_full_p50" in r for r in rows):
        written += ranked_and_scaling(
            rows, out, "bench-authz-pct", "Authorization, single calls (p50 and p99)",
            [authz_panel("_p50", "p50"), authz_panel("_p99", "p99")], xr, ylab)
    written += ranked_and_scaling(
        rows, out, "bench-cold", "Cold start (policies, entities and one request loaded, then "
        "authorized; no schema), mean end to end", [cold_panel("_mean", "mean")], xr, ylab)
    written += ranked_and_scaling(
        rows, out, "bench-cold-pct", "Cold start, single runs (p50 and p99)",
        [cold_panel("_p50", "p50"), cold_panel("_p99", "p99")], xr, ylab)
    vrows = [r for r in rows if "val_v_compiled_schema" in r]
    if vrows:
        written += ranked_and_scaling(
            vrows, out, "bench-validated-cold", "Cold start with validation (schema, policies, "
            "entities and request from protobuf, validated), mean end to end",
            [cold_valid_panel("_mean", "mean")], xr, ylab)
        written += ranked_and_scaling(
            vrows, out, "bench-validated-authz", "Authorization of one request, the store "
            "loaded and validated", [authz_valid_panel()], xr, ylab)
    written += ranked_and_scaling(
        rows, out, "bench-offline", "Offline costs against cedar-policy's validator",
        [offline_panel()], "ratio over the validator (right of the grey line: faster)", ylab)
    written += [steps(rows, out)]
    if vrows:
        written += [steps_validated(vrows, out)]
    return written


def by_case(rows, cases):
    return [r for c in cases for r in rows if r["case"] == c]


def steps(rows, out):
    return cold(by_case(rows, STEP_CASES), out)


def steps_validated(rows, out):
    return cold_validation(by_case(rows, STEP_CASES), out)



def main():
    rows_file = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "docs" / "figures" / "bench-rows.json"
    saved = json.loads(rows_file.read_text())
    rows = saved["rows"] if isinstance(saved, dict) else saved
    out = Path(sys.argv[2]) if len(sys.argv) > 2 else ROOT / "docs" / "figures"
    out.mkdir(parents=True, exist_ok=True)
    written = charts(rows, out)
    for p in written:
        print(p)


if __name__ == "__main__":
    main()
