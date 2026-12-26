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

"""Checks on the sources that a pull request may change without a review (guarantees/README.md).

    scripts/check_covered_sources.py

The files covered by the proofs (`guarantees/review-paths.txt`) are built in CI, and a Lean file runs
code while it is built. This fails if:

1. a covered Lean file contains a construct that runs code at build time, reads or writes files, links
   native code, stops the file early (`#exit`) or turns off the kernel check (`skipKernelTC`);
2. a covered Rust file includes a file that the rules do not cover (`include!`, `include_str!`,
   `include_bytes!`, `#[path]`);
3. a Lean file of a `verif` library is not imported, directly or not, by the root of the library, so
   that `lake build` would not check it.
"""
import os
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import review_gate as g  # noqa: E402

REPO = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))

LEAN_FORBIDDEN = [
    (r"\brun_cmd\b|\brun_elab\b|\brun_meta\b", "runs code at build time"),
    (r"\binitialize\b|\bbuiltin_initialize\b", "runs code when the module is loaded"),
    (r"\bIO\.(Process|FS|getEnv|setEnv|Prim|getRandomBytes)\b", "reaches the file system, the environment or processes"),
    (r"#eval\b", "evaluates code at build time"),
    (r"\bunsafe\b|\bunsafeCast\b|\bunsafeIO\b|\bunsafeBaseIO\b", "uses unsafe code"),
    (r"\bimplemented_by\b|@\[\s*(extern|export|init)\b", "replaces or exports native code"),
    (r"#exit\b", "stops the file: what follows is not checked"),
    (r"\bskipKernelTC\b", "turns off the kernel check"),
]
RUST_FORBIDDEN = [
    (r"\binclude!\s*\(|\binclude_str!\s*\(|\binclude_bytes!\s*\(", "includes a file"),
    (r"#!?\[path\b", "mounts a module from another path"),
]


def strip_lean(src):
    """The code of a Lean file, without comments and string literals."""
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth:
            if src.startswith("/-", i):
                depth += 1; i += 2
            elif src.startswith("-/", i):
                depth -= 1; i += 2
            else:
                out.append("\n" if src[i] == "\n" else " "); i += 1
        elif src.startswith("/-", i):
            depth = 1; i += 2
        elif src.startswith("--", i):
            while i < n and src[i] != "\n":
                i += 1
        elif src[i] == '"':
            i += 1
            while i < n and src[i] != '"':
                i += 2 if src[i] == "\\" else 1
            i += 1
            out.append('""')
        else:
            out.append(src[i]); i += 1
    return "".join(out)


def strip_rust(src):
    src = re.sub(r"/\*.*?\*/", lambda m: "\n" * m.group(0).count("\n"), src, flags=re.S)
    src = re.sub(r'"(\\.|[^"\\])*"', '""', src)
    return re.sub(r"//[^\n]*", "", src)


def tracked():
    return subprocess.run(["git", "ls-files"], cwd=REPO, capture_output=True, text=True, check=True).stdout.split("\n")


def scan(files, rules, strip, patterns, problems):
    for f in files:
        code = strip(open(os.path.join(REPO, f), encoding="utf-8", errors="replace").read())
        for pat, why in patterns:
            for m in re.finditer(pat, code):
                line = code.count("\n", 0, m.start()) + 1
                problems.append(f"{f}:{line}: `{m.group(0).strip()}` {why}")


IMPORT = re.compile(r"^\s*(?:public\s+|meta\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.«»]+)", re.M)


def orphans(files, problems):
    for lakefile in [f for f in files if re.fullmatch(r"(cedar[a-z-]*/)?verif/lakefile\.lean", f)]:
        d = os.path.dirname(lakefile)
        roots = re.findall(r"roots := #\[`(\w+)\]", open(os.path.join(REPO, lakefile)).read())
        lean = {f for f in files if f.startswith(d + "/") and f.endswith(".lean")}
        seen, todo = set(), [f"{d}/{r}.lean" for r in roots]
        while todo:
            f = todo.pop()
            if f in seen or f not in lean:
                continue
            seen.add(f)
            for mod in IMPORT.findall(strip_lean(open(os.path.join(REPO, f)).read())):
                todo.append(f"{d}/" + mod.replace(".", "/") + ".lean")
        for f in sorted(lean):
            if any(f.startswith(f"{d}/{r}/") for r in roots) and f not in seen:
                problems.append(f"{f}: not imported by the root of its library ({', '.join(roots)}), so `lake build` does not check it")


def selftest():
    def hits(src, pats=LEAN_FORBIDDEN, strip=strip_lean):
        out = []
        scan_src = strip(src)
        for pat, _ in pats:
            out += re.findall(pat, scan_src)
        return out
    bad = ["run_cmd IO.println \"x\"", "initialize foo : IO Unit", "def f := IO.FS.readFile \"a\"", "#eval 1", "unsafe def f := 1",
           "@[implemented_by g] def f := 1", "@[extern \"c\"] opaque f : Nat", "#exit", "set_option debug.skipKernelTC true"]
    ok = ["-- run_cmd in a comment", "/- #eval 1 /- nested #exit -/ still comment -/", "def s := \"IO.Process and #exit\"",
          "theorem t : True := trivial", "/-- docs: unsafe -/ def f := 1"]
    for b in bad:
        assert hits(b), f"not detected: {b}"
    for o in ok:
        assert not hits(o), f"false positive: {o}"
    assert hits('include_str!("../x")', RUST_FORBIDDEN, strip_rust) and not hits('// include!("x")', RUST_FORBIDDEN, strip_rust)


def main():
    selftest()
    rules = g.load_rules(open(g.RULES_FILE).read())
    files = [f for f in tracked() if f]
    cov = [f for f in files if g.covered(f, rules)]
    problems = []
    scan([f for f in cov if f.endswith(".lean")], rules, strip_lean, LEAN_FORBIDDEN, problems)
    scan([f for f in cov if f.endswith(".rs")], rules, strip_rust, RUST_FORBIDDEN, problems)
    orphans(files, problems)
    if problems:
        print("\n".join(problems))
        print(f"{len(problems)} problem(s)")
        return 1
    print(f"{len(cov)} covered files scanned: no build-time code, no included files, no orphan modules")
    return 0


if __name__ == "__main__":
    sys.exit(main())
