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

"""Shared drawing code of the charts of docs/DESIGN.md (§6): the ranked plot and the
scaling scatter.

Both take `rows` (one per case) and `panels`. A panel is a dict with

* `title`: the panel's title;
* `base`: a function of a row, the baseline value (cedar-policy's, or the text's size);
* `base_label`: the name of the baseline, for the column of baseline values;
* `systems`: dicts with `label`, `fn` (a function of a row, the value; None or 0 when
  there is none), `color`, `marker`, and optionally `base` (a baseline of its own),
  `size` and `edge`.

A smaller value is better, so the ratio of a system on a case is baseline / value, and
a ratio above 1 is better than the baseline.

`ranked` draws one dot per system and case, the cases ordered from the largest baseline
to the smallest, on the ratio, log scale, with a line through the dots of each case.
`scatter` draws the value of each system against the baseline of the same case, both
log scale, with the lines of equal value and of 10, 100 and 1000 times smaller.
"""

import math
import textwrap
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.ticker import FuncFormatter, LogLocator  # noqa: E402


def human_ns(ns):
    """`ns` with a unit and three significant digits."""
    for scale, u in ((1e9, "s"), (1e6, "ms"), (1e3, "µs")):
        if ns >= scale:
            return f"{ns / scale:.3g} {u}"
    return f"{ns:.3g} ns"


def human_bytes(b):
    if b >= 1e6:
        return f"{b / 1e6:.3g} MB"
    if b >= 1e3:
        return f"{b / 1e3:.3g} KB"
    return f"{b:.0f} B"


def times(x):
    if x >= 100:
        return f"{x:.0f}×"
    return f"{x:.1f}×" if x >= 0.95 else f"{x:.2g}×"


def save(fig, path, **kw):
    """Write `path` (PNG) and the same figure as PDF next to it."""
    fig.savefig(path, dpi=110, **kw)
    fig.savefig(path.with_suffix(".pdf"), **kw)


def case_label(r):
    if "entities" in r:
        return f"{r['case']}  ({r['entities']} ent, {r['policies']} pol)"
    return f"{r['case']}  ({r['policies']} pol)"


def ratio(r, system, panel):
    base = (system.get("base") or panel["base"])(r)
    v = system["fn"](r)
    if not v or not base:
        return None
    return base / v


def geomean(rows, system, panel):
    ls = [math.log(x) for x in (ratio(r, system, panel) for r in rows) if x]
    return math.exp(sum(ls) / len(ls)) if ls else None


def panel_title(rows, panel, per_line=2):
    parts = []
    for s in panel["systems"]:
        g = geomean(rows, s, panel)
        if g:
            parts.append(f"{s['label']} {times(g)}")
    lines = [panel["title"], "geometric mean: " + ", ".join(parts[:per_line])]
    lines += [", ".join(parts[i:i + per_line]) for i in range(per_line, len(parts), per_line)]
    return "\n".join(lines)


def legend(fig, panels, ncol, h):
    seen = {}
    for p in panels:
        for s in p["systems"]:
            seen.setdefault(s["label"], s)
    handles = [plt.Line2D([], [], linestyle="", marker=s["marker"], color=s["color"],
                          markersize=7, markeredgecolor="black" if s.get("edge") else "none",
                          label=l) for l, s in seen.items()]
    fig.legend(handles=handles, loc="lower center", ncol=ncol, frameon=False, fontsize=9,
               bbox_to_anchor=(0.5, 0.0))
    return 0.55 / h + 0.3 / h * math.ceil(len(handles) / ncol)


def ranked(rows, panels, out, name, title, xlabel, fmt, width=None):
    order = sorted(rows, key=lambda r: -panels[0]["base"](r))
    n, k = len(order), len(panels)
    h = 0.27 * n + 2.6
    w = width or (11 if k == 1 else 5.6 * k + 3.4)
    fig, axes = plt.subplots(1, k, figsize=(w, h), sharey=True, squeeze=False)
    axes = axes[0]
    for pi, (ax, p) in enumerate(zip(axes, panels)):
        allr = [x for s in p["systems"] for r in order if (x := ratio(r, s, p))]
        lo, hi = min(allr + [1]) / 1.6, max(allr + [1]) * 1.6
        for i, r in enumerate(order):
            xs = [x for s in p["systems"] if (x := ratio(r, s, p))]
            if len(xs) > 1:
                ax.plot([min(xs), max(xs)], [i, i], color="#bbbbbb", lw=1, zorder=1)
            if i % 2:
                ax.axhspan(i - 0.5, i + 0.5, color="#f4f4f4", zorder=0)
        for j, s in enumerate(p["systems"]):
            pts = [(ratio(r, s, p), i) for i, r in enumerate(order)]
            pts = [(x, i) for x, i in pts if x]
            ax.scatter([x for x, _ in pts], [i for _, i in pts],
                       s=s.get("size", 46 if s.get("edge") else 28), color=s["color"],
                       marker=s["marker"], zorder=6 - j,
                       edgecolor="black" if s.get("edge") else "none", linewidth=0.7)
        ax.axvline(1, color="#7f7f7f", lw=1.5, zorder=2)
        ax.set_xscale("log")
        ax.set_xlim(lo, hi)
        ax.xaxis.set_major_formatter(FuncFormatter(lambda v, _: f"{v:g}×"))
        ax.grid(axis="x", alpha=0.3)
        ax.set_xlabel(xlabel, fontsize=9)
        ax.set_title(panel_title(order, p, 2 if k <= 2 else 1), fontsize=9)
        ax.tick_params(axis="x", labelsize=8)
        for i, r in enumerate(order):
            b = p["base"](r)
            ax.text(1.012, i, fmt(b), transform=ax.get_yaxis_transform(), va="center",
                    fontsize=7.5, color="#555555")
        ax.text(1.012, -1.0, p.get("base_label", "baseline"), transform=ax.get_yaxis_transform(),
                fontsize=7.5, color="#555555", va="center")
    axes[0].set_yticks(range(n))
    axes[0].set_yticklabels([case_label(r) for r in order], fontsize=8.5)
    axes[0].set_ylim(n - 0.5, -0.5)
    bottom = legend(fig, panels, ncol=min(5, sum(len(p["systems"]) for p in panels)), h=h)
    fig.suptitle(textwrap.fill(title, int(w * 8.5)), fontsize=11)
    fig.tight_layout(rect=(0, bottom, 1, 1 - 0.55 / h))
    path = out / name
    save(fig, path)
    plt.close(fig)
    return path


def scatter(rows, panels, out, name, title, xlabel, ylabel, fmt, labels=None, better="faster"):
    """`labels`: case -> offset in points of its label, on the first system of each panel."""
    k = len(panels)
    ncols = k if k <= 2 else 2
    nrows = (k + ncols - 1) // ncols
    fig, axes = plt.subplots(nrows, ncols, figsize=(7.6 * ncols, 7.4 * nrows), squeeze=False)
    for ax in axes.flat[k:]:
        ax.axis("off")
    for ax, p in zip(axes.flat, panels):
        vals = [s["fn"](r) for s in p["systems"] for r in rows if s["fn"](r)]
        bases = [(s.get("base") or p["base"])(r) for s in p["systems"] for r in rows]
        allv = vals + [b for b in bases if b]
        lo, hi = min(allv) / 1.6, max(allv) * 1.6
        xs = [lo, hi]
        ax.plot(xs, xs, color="black", lw=1.5, zorder=2)
        ax.text(hi / 3, hi / 3 * 0.75, "same as the baseline", rotation=40, fontsize=8, ha="right")
        for f in (10, 100, 1000):
            ax.plot(xs, [x / f for x in xs], color="#999999", lw=0.9, ls="--", zorder=1)
            if hi / 3 / f > lo * 3:
                ax.text(hi / 3, hi / 3 / f * 0.75, f"{f}× {better}", rotation=40, fontsize=8,
                        color="#666666", ha="right")
        for j, s in enumerate(p["systems"]):
            pts = [((s.get("base") or p["base"])(r), s["fn"](r)) for r in rows if s["fn"](r)]
            ax.scatter([a for a, _ in pts], [b for _, b in pts], s=s.get("size", 34 if s.get("edge") else 20),
                       color=s["color"], marker=s["marker"], zorder=6 - j, alpha=0.85,
                       edgecolor="white", linewidth=0.3)
        s0 = next((s for s in p["systems"] if s.get("labelled")), p["systems"][0])
        for r in rows:
            if labels and r["case"] in labels and s0["fn"](r):
                ax.annotate("/".join(r["case"].split("/")[-2 if r["case"].endswith(("templated", "static")) else -1:]), ((s0.get("base") or p["base"])(r), s0["fn"](r)),
                            fontsize=7.5, xytext=labels[r["case"]], textcoords="offset points",
                            arrowprops=dict(arrowstyle="-", color="#888888", lw=0.6))
        ax.set_xscale("log")
        ax.set_yscale("log")
        ax.set_xlim(lo, hi)
        ax.set_ylim(lo, hi)
        for a in (ax.xaxis, ax.yaxis):
            a.set_major_locator(LogLocator(base=10, numticks=12))
            a.set_major_formatter(FuncFormatter(lambda v, _: fmt(v).replace(".0 ", " ")))
            a.set_minor_formatter(FuncFormatter(lambda v, _: ""))
        ax.set_aspect("equal")
        ax.grid(alpha=0.25)
        ax.tick_params(labelsize=8)
        ax.set_xlabel(xlabel, fontsize=9)
        ax.set_ylabel(ylabel, fontsize=9)
        ax.set_title(p["title"], fontsize=10)
    w, h = fig.get_size_inches()
    bottom = legend(fig, panels, ncol=min(2 if k == 1 else 5, sum(len(p["systems"]) for p in panels)), h=h)
    fig.suptitle(textwrap.fill(title, int(w * 8.5)), fontsize=11)
    fig.tight_layout(rect=(0, bottom, 1, 1 - 0.55 / h))
    path = out / name
    save(fig, path)
    plt.close(fig)
    return path
