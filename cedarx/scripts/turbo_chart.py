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

"""Charts of the turbo numbers of docs/DESIGN.md (§6.4).

    scripts/turbo_table.py --write-design
    scripts/turbo_chart.py [ROWS] [OUT_DIR]

Reads the rows `turbo_table.py` writes (default ROWS: docs/figures/turbo-rows.json) and writes, for each loader,
a ranked and a scaling figure (PNG and PDF) to OUT_DIR (default: docs/figures), `bench-turbo-ranked.png` and `bench-turbo-scaling.png` for the sets loaded by `from_bytes`,
`bench-turbo-optims-ranked.png` and `bench-turbo-optims-scaling.png` for `from_bytes_with`. Two panels (decision and full
program), each with `turbo` and `turbo-memo`, on the ratio of the build's time to the default build's (below 1 is
faster; the band is 3%). The ranked figure has one row per case, ordered by the default build's decision time; the scaling
figure has the ratio against the default build's time. They are drawn here, not by `chart_lib.py`, because the ratios
are within 0.8 to 1.2 and the ratio axis of `chart_lib.py` is too wide for that.
"""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import math  # noqa: E402
import matplotlib  # noqa: E402
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from chart_lib import case_label, save  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
LOADERS = [("from_bytes", "bench-turbo"), ("from_bytes_with", "bench-turbo-optims")]
BUILDS = [("turbo", "o", "#4c72b0"), ("turbo-memo", "D", "#c44e52")]


def draw(rows, times, out, name, loader, ranked):
    """One figure, two panels (decision, full): the ratio build / default build of each case."""
    order = sorted(rows, key=lambda r: -times["default"][r["case"]][0])
    fig, axes = plt.subplots(1, 2, figsize=(12, 0.27 * len(order) + 2.6) if ranked else (13, 5.8), sharey=True, squeeze=False)
    for k, (ax, prog) in enumerate(zip(axes[0], ("decision program", "full program"))):
        parts = []
        for b, mk, col in BUILDS:
            ys = [times[b][r["case"]][k] / times["default"][r["case"]][k] for r in order]
            parts.append(f"{b} {math.exp(sum(map(math.log, ys)) / len(ys)):.3f}")
            if ranked:
                ax.scatter(ys, range(len(order)), marker=mk, color=col, s=26, label=b, zorder=3)
            else:
                ax.scatter([times["default"][r["case"]][k] for r in order], ys, marker=mk, color=col, s=22, label=b, zorder=3)
        ax.set_title(f"{prog}\ngeometric mean of build / default: " + ", ".join(parts), fontsize=9)
        if ranked:
            ax.axvline(1, color="#7f7f7f", lw=1.5)
            ax.axvspan(0.97, 1.03, color="#eeeeee", zorder=0)
            ax.set_xlim(0.78, 1.12)
            ax.set_xlabel("build's time / default build's time (left of the grey line: faster)", fontsize=9)
            ax.set_yticks(range(len(order)))
            ax.set_yticklabels([case_label(r) for r in order], fontsize=8)
            ax.set_ylim(len(order) - 0.5, -0.5)
            ax.grid(axis="x", alpha=0.3)
        else:
            ax.axhline(1, color="#7f7f7f", lw=1.5)
            ax.axhspan(0.97, 1.03, color="#eeeeee", zorder=0)
            ax.set_xscale("log")
            ax.set_ylim(0.78, 1.12)
            ax.set_xlabel("default build, ns per request", fontsize=9)
            ax.grid(alpha=0.3)
    if not ranked:
        axes[0][0].set_ylabel("build's time / default build's time (below 1: faster)")
    axes[0][0].legend(loc="upper right" if not ranked else "lower right", fontsize=8)
    fig.suptitle(f"turbo and turbo-memo against the default build, sets loaded by {loader}; grey band: within 3%", fontsize=10)
    fig.tight_layout(rect=(0, 0, 1, 0.97 if not ranked else 0.985))
    path = out / name
    save(fig, path)
    plt.close(fig)
    return path


def main():
    rows_file = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "docs" / "figures" / "turbo-rows.json"
    data = json.loads(rows_file.read_text())
    out = Path(sys.argv[2]) if len(sys.argv) > 2 else ROOT / "docs" / "figures"
    out.mkdir(parents=True, exist_ok=True)
    rows = data["rows"]
    for loader, name in LOADERS:
        for ranked, kind in ((True, "ranked"), (False, "scaling")):
            print(draw(rows, data["times"][loader], out, f"{name}-{kind}.png", loader, ranked))


if __name__ == "__main__":
    main()
