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

"""The memory charts of docs/DESIGN.md (§6.3).

    scripts/memory_table.py --write-design   # writes docs/figures/memory-rows.json
    scripts/memory_chart.py [ROWS] [OUT_DIR]

Writes `bench-memory-ranked.png` and `bench-memory-scaling.png`, each with a PDF, to
OUT_DIR (default docs/figures), drawn by `chart_lib.py` like the others of
`bench_chart.py`: all the cases in one panel per measurement, a smaller value is better.
The panels are the live heap after loading the policies (baseline: cedar-policy from
text), after loading the entities (baseline: cedar-policy from JSON), after everything
with validation (baseline: cedar-policy), and the bytes allocated per authorization
(baseline: cedar-policy). `is_authorized_into` and `decide` allocate nothing and are not
drawn, and the high-water marks of the loads are in the tables of §6.3.
"""

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from chart_lib import human_bytes, ranked, scatter  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
GREY, DARK, RED, PINK = "#aaaaaa", "#555555", "#c44e52", "#f08a8c"


def sysm(label, key, color, marker, edge=False):
    return {"label": label, "fn": lambda r: r.get(key), "color": color, "marker": marker,
            "edge": edge}


PANELS = [
    {"title": "policies after loading", "base": lambda r: r["c_pol_text_live"],
     "base_label": "cedar-policy,\ntext",
     "systems": [sysm("cedarx, full artifact", "v_full_live", RED, "o", True),
                 sysm("cedarx, decision artifact", "v_dec_live", PINK, "D"),
                 sysm("cedar-policy, protobuf", "c_pol_proto_live", GREY, "P")]},
    {"title": "entities after loading (no schema)", "base": lambda r: r["c_ent_json_live"],
     "base_label": "cedar-policy,\nJSON",
     "systems": [sysm("cedarx store, protobuf", "v_ent_proto_live", RED, "o", True),
                 sysm("cedarx store, JSON", "v_ent_json_live", PINK, "D"),
                 sysm("cedar-policy, protobuf", "c_ent_proto_live", GREY, "P")]},
    {"title": "schema, policies and entities with validation", "base": lambda r: r["c_valid_live"],
     "base_label": "cedar-policy",
     "systems": [sysm("cedarx, checked", "v_valid_live", RED, "o", True)]},
    {"title": "bytes allocated per authorization", "base": lambda r: r["cedar_bytes"],
     "base_label": "cedar-policy",
     "systems": [sysm("cedarx full program", "full_bytes", RED, "o", True),
                 sysm("cedarx Session", "session_bytes", PINK, "D")]},
]
LABELS = {"scope_eq": (6, -12), "large_hierarchy": (6, -12), "doc_sharing": (8, -3),
          "tax_preparer": (10, -18)}


def main():
    rows_file = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "docs" / "figures" / "memory-rows.json"
    rows = json.loads(rows_file.read_text())["rows"]
    out = Path(sys.argv[2]) if len(sys.argv) > 2 else ROOT / "docs" / "figures"
    out.mkdir(parents=True, exist_ok=True)
    print(ranked(rows, PANELS, out, "bench-memory-ranked.png",
                 "Memory: ratio of cedar-policy's to cedarx's, cases ranked by the live heap of "
                 "cedar-policy's policies",
                 "ratio over cedar-policy (right of the grey line: smaller)", human_bytes, width=24))
    print(scatter(rows, PANELS, out, "bench-memory-scaling.png",
                  "Memory: one dot per case; below the line is smaller than cedar-policy",
                  "cedar-policy", "cedarx", human_bytes, LABELS, better="smaller"))


if __name__ == "__main__":
    main()
