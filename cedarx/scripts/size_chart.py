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

"""The size charts of docs/DESIGN.md (§6): the size of each policy set as text, as
cedar-policy's protobuf, and as the two cedarc artifacts (`cedarc --full`,
`cedarc --decision`), and of the schema as text, as protobuf and as the compiled schema.

    cargo run --release --example sizes   # writes docs/figures/size-rows.json
    scripts/size_chart.py [ROWS] [OUT_DIR]

Writes to OUT_DIR (default docs/figures), each as PNG and PDF:

* `bench-size-ranked.png` and `bench-size-scaling.png`, drawn by `chart_lib.py` like the
  others of `bench_chart.py`: all the cases in one panel per size, the ratio of the
  text's size to the other's (right of the grey line: smaller than the text). The panels
  are the policy set (protobuf, full artifact, decision artifact) and the schema
  (protobuf, `.cesc`).
* `bench-size-parts.png`: the parts of each artifact as shares of it, the full artifact
  above the decision artifact: the header (the magic, the metadata without its
  sections, the policy table and the kind byte), the sections of the metadata (on a set
  with templates, the templates, the link rows and, in the decision artifact, the
  forbids program), the literal arena and the instructions.
"""

import json
import sys
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

sys.path.insert(0, str(Path(__file__).resolve().parent))
from chart_lib import human_bytes as human, ranked, save, scatter  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]


def sysm(label, key, color, marker, edge=False):
    return {"label": label, "fn": lambda r: r.get(key), "color": color, "marker": marker,
            "edge": edge}


PANELS = [
    {"title": "policy set", "base": lambda r: r["text_bytes"], "base_label": "text",
     "systems": [sysm("cedarx, full artifact", "artifact_bytes", "#c44e52", "o", True),
                 sysm("cedarx, decision artifact", "dec_artifact_bytes", "#f08a8c", "D"),
                 sysm("cedar-policy protobuf", "proto_bytes", "#aaaaaa", "P")]},
    {"title": "schema", "base": lambda r: r["schema_text_bytes"], "base_label": "text",
     "systems": [sysm("compiled schema (.cesc)", "cesc_bytes", "#55a868", "^"),
                 sysm("cedar-policy protobuf (schema)", "schema_proto_bytes", "#555555", "X")]},
]
LABELS = {"scope_eq": (6, -12), "large_hierarchy": (6, -12), "doc_sharing": (8, -3),
          "tax_preparer": (10, -18)}


def parts_figure(rows, out):
    n = len(rows)
    labels = [f"{r['case']} ({r['policies']})" for r in rows]
    fig, bx = plt.subplots(figsize=(10, 0.3 * n + 2.2))
    bars = [
        (-0.19, "artifact_bytes", [
            ("header and policy table", lambda r: r["table_bytes"], "#dddddd"),
            ("sections (templates and links)", lambda r: r["sections_bytes"], "#9e9e9e"),
            ("full: literal arena", lambda r: r["full_arena_bytes"], "#a6c8e8"),
            ("full: instructions", lambda r: r["full_instr_bytes"], "#4c72b0"),
        ]),
        (0.19, "dec_artifact_bytes", [
            (None, lambda r: r["dec_table_bytes"], "#dddddd"),
            (None, lambda r: r["dec_sections_bytes"], "#9e9e9e"),
            ("decision: literal arena", lambda r: r["dec_arena_bytes"], "#f2c79b"),
            ("decision: instructions", lambda r: r["dec_instr_bytes"], "#dd8452"),
        ]),
    ]
    for off, total, parts in bars:
        left = [0.0] * n
        ys = [i + off for i in range(n)]
        for label, f, color in parts:
            vals = [100 * f(r) / r[total] for r in rows]
            bx.barh(ys, vals, left=left, height=0.36, color=color, label=label)
            for y, l0, v in zip(ys, left, vals):
                if v >= 9:
                    bx.text(l0 + v / 2, y, f"{v:.0f}%", ha="center", va="center", fontsize=6.5)
            left = [a + v for a, v in zip(left, vals)]
    for i, r in enumerate(rows):
        bx.text(101, i, f"{r['full_instrs']} / {r['dec_instrs']}", va="center", fontsize=7.5)
    bx.set_xlim(0, 125)
    bx.set_xticks(range(0, 101, 20))
    bx.set_xlabel("share of each artifact (%), full above decision\nat the right: instructions, full / decision")
    bx.legend(loc="upper center", bbox_to_anchor=(0.5, -0.5 / n - 0.02), ncol=3, frameon=False,
              fontsize=8)
    bx.set_title("Parts of the artifacts", fontsize=11)

    bx.set_yticks(range(n))
    bx.set_yticklabels(labels, fontsize=8.5)
    bx.invert_yaxis()
    bx.set_title("Parts of the artifacts, as shares of each", fontsize=11)
    fig.tight_layout()
    p = out / "bench-size-parts.png"
    save(fig, p, bbox_inches="tight")
    plt.close(fig)
    return p


def main():
    rows_file = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "docs" / "figures" / "size-rows.json"
    rows = json.loads(rows_file.read_text())["rows"]
    out = Path(sys.argv[2]) if len(sys.argv) > 2 else ROOT / "docs" / "figures"
    out.mkdir(parents=True, exist_ok=True)
    print(ranked(rows, PANELS, out, "bench-size-ranked.png",
                 "Size: ratio of the text's size to the compiled or protobuf size, cases ranked "
                 "by the policy text's size", "ratio over the text (right of the grey line: smaller)",
                 human, width=15))
    print(scatter(rows, PANELS, out, "bench-size-scaling.png",
                  "Size: one dot per case; below the line is smaller than the text",
                  "text", "size of the encoding", human, LABELS, better="smaller"))
    print(parts_figure(rows, out))


if __name__ == "__main__":
    main()
