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

"""Charts of the batched-authorization numbers of docs/DESIGN.md (§6.1).

    scripts/bench_batch.py --write-design
    scripts/batch_chart.py [ROWS] [OUT_DIR]

Reads the rows `bench_batch.py` writes (default ROWS: docs/figures/batch-rows.json) and
writes `bench-batch-ranked.png` and `bench-batch-scaling.png`, each with a PDF, to
OUT_DIR (default: docs/figures). The two figures are drawn by `chart_lib.py` like the
others of `bench_chart.py`: all the cases in one panel, with the time per request of a
batch of N requests, the load included, (load + batch) / N, of cedarx against
cedar-policy's, for N = 10, 100 and 1000. The ratio of the totals is the same ratio.
"""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from bench_batch import batch  # noqa: E402
from chart_lib import human_ns, ranked, scatter  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
SIZES = (10, 100, 1000)
COLORS = {10: "#f2a7a8", 100: "#d9696b", 1000: "#a12a2d"}
MARKERS = {10: "D", 100: "s", 1000: "o"}
LABELS = {"scope_eq": (6, -12), "large_context": (-8, 10), "large_hierarchy": (6, -12),
          "doc_sharing": (8, -3), "tax_preparer": (10, -18)}


def panel(rows):
    def cedar(n):
        return lambda r: (r["c_load"] + batch(r, n)["cedar"]) / n

    def vm(n):
        return lambda r: (r["v_load"] + batch(r, n)["vm"]) / n

    return {"title": "time per request, load included", "base": cedar(10),
            "base_label": "cedar-policy,\nN = 10",
            "systems": [{"label": f"cedarx, batch of {n}", "fn": vm(n), "base": cedar(n),
                         "color": COLORS[n], "marker": MARKERS[n], "edge": n == 1000}
                        for n in SIZES]}


def main():
    rows_file = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "docs" / "figures" / "batch-rows.json"
    rows = json.loads(rows_file.read_text())["rows"]
    out = Path(sys.argv[2]) if len(sys.argv) > 2 else ROOT / "docs" / "figures"
    out.mkdir(parents=True, exist_ok=True)
    p = [panel(rows)]
    what = "Batched authorization (load once, then N requests), time per request with the load included"
    for f in (ranked(rows, p, out, "bench-batch-ranked.png", what + ": ratio over cedar-policy, "
                     "cases ranked by cedar-policy at N = 10",
                     "ratio over cedar-policy at the same N (right of the grey line: faster)", human_ns),
              scatter(rows, p, out, "bench-batch-scaling.png", what + ": one dot per case and N; below "
                      "the line is faster than cedar-policy", "cedar-policy, at the same N",
                      "cedarx", human_ns, LABELS)):
        print(f)


if __name__ == "__main__":
    main()
