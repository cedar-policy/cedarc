#!/usr/bin/env bash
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

# Run every check that the repository is verified, in order, and stop at the first failure.
# One line per check: "ok" with a count, or "FAIL" with the last lines of its log.
#
#   scripts/verify_all.sh [--skip-extract] [--skip-tests]
#
# THIS RUNS LONG. With the Lake build caches in place (spec/.lake, cedarx/verif/.lake,
# cedarz/verif/.lake, cedarc/verif/.lake, cedar-common/verif/.lake, verif/.lake) it takes about 13 minutes on
# 8 cores (3 for the Aeneas extraction of the four kernels, 3 for the cedarx and cedarz `cargo test` runs, 7 for
# the cedarx-integration one, whose differential tests run cedarc-dump and both cedarc binaries on the
# benchmark cases). On a
# clean cache it takes hours: Lake builds the Cedar spec, Mathlib and Aeneas's Lean library
# (cedarx/verif/.lake/packages), and then the jobs of cedar-common/verif, cedarx/verif,
# cedarz/verif and cedarc/verif.
#
# The checks, in order:
#   1  toolchains   spec, cedar-common/verif, cedarx/verif, cedarz/verif, cedarc/verif and verif
#                   pin the same Lean; the
#                   Aeneas and Charon in $AENEAS_DIR are the revisions cedarx/verif/lakefile.lean
#                   and charon-pin name, and cedarc/verif/lakefile.lean and verif/lakefile.lean pin
#                   the same Aeneas
#   2  spec         `lake build` in spec/: CedarxSpec, CedarcSpec, CedarzSpec, CedarxProto,
#                   with their axiom guards (CedarcSpec/Axioms.lean, CedarzSpec/Axioms.lean)
#   3  spec-exes    the Lean executables the Rust tests run (cedarc, the reference of the
#                   differential tests, cedarc-dump, cedarx-spec, ...)
#   4  spec-tests   `lake exe tests` in spec/
#   5  extract      Aeneas on the four kernels (cedar-common-kernel first: the others use its
#                   translation) gives the Lean files that are checked in
#   6  common-verif `lake build` in cedar-common/verif/ (with CommonProofs/Axioms.lean): the
#                   extension parsers that cedarc, cedarx and cedarz use
#   7  cedarx-verif `lake build` in cedarx/verif/ (with CedarxProofs/Axioms.lean)
#   8  cedarz-verif `lake build` in cedarz/verif/ (with CedarzProofs/Axioms.lean)
#   9  cedarc-verif `lake build` in cedarc/verif/ (with CedarcProofs/Axioms.lean)
#   9a verif        `lake build` in verif/ (with Verif/Axioms.lean): the theorems that compose
#                   cedarc/verif and cedarx/verif
#  10  no-sorry     no sorry, admit, native_decide or axiom in the sources of the Lean packages
#  11  guarantees   scripts/check_guarantees.sh: every backticked name of GUARANTEES.md occurs in the
#                   sources, the theorems it names are Lean theorems or Verus proof fns, and the
#                   Lean ones have an `#print axioms` guard; the tags of §7 are the sections of
#                   guarantees/manifest.txt
#  11a covered-sources scripts/check_covered_sources.py: the files that need no review run no code when
#                   built, include no other file, and every Lean file of a `verif` library is imported by its root
#  11b guarantee-lock scripts/guarantee_lock.sh --check: the meaning of every guarantee, the pinned
#                   versions and the trusted constructs are those of guarantees/ (guarantees/README.md)
#  12  verus-common cedar-common/kernel/verus/verify.sh, 0 errors, and `cargo test --release`
#                   in cedar-common/kernel/
#  13  verus-cedarx cedarx/kernel/verus/verify.sh, 0 errors
#  14  verus-cedarz cedarz/kernel/verus/verify.sh, 0 errors, and cedarz/kernel/scripts/check.sh
#  15  verus-cedarc cedarc/kernel/verus/verify.sh, 0 errors
#  16  docs         `cargo check` of cedarx with the default features, `cedar` and
#                   `experimental` (the feature split compiles); `RUSTDOCFLAGS="-D warnings" cargo doc
#                   --no-deps` for cedarx (default, and `cedar,experimental`), cedarz
#                   (`cedar`) and cedarc; `cargo test --doc` in cedarx, which compiles and runs the
#                   "Use" snippet of cedarx/README.md
#  17  rust-cedarc  `cargo build --release` in cedarc/: the cedarc binary that the tests of the
#                   command line of cedarx-integration run ($CEDARC)
#  18  cargo-cedarx `cargo test --release --features cedar,internals,experimental` in cedarx/
#  19  cargo-cedarz `cargo test --release --features cedar` in cedarz/
#  20  cargo-cedarc `cargo test --release --workspace` in cedarc/ (the kernel's tests, input and dump)
#  21  cargo-cedarx-integration
#                   `cargo test --release --features experimental,turbo-memo` in cedarx-integration/
#                   (the tests that need both cedarc and cedarx: the cedarx differential tests, and the
#                   differential tests of cedarc on the cases of docs/DESIGN.md §6: typing_diff against
#                   cedarc-dump --typing, ir_dump and backend_diff against cedarc-dump --ir and
#                   the compiled policy sets of the Lean cedarc, static_diff of the whole pipeline against
#                   the compiled policy sets of the Lean cedarc, template_diff of the compiled policy sets with
#                   templates and of relink against the Lean cedarc and cedarc relink,
#                   schema_diff of the compiled schema against cedarc --schema, cli_diff of
#                   the Rust cedarc binary against the Lean one; the Lean cedarc is
#                   $CEDARC_LEAN)
#  22  demo         `./demo.sh build`, then `ITERS=10 ./demo.sh all` in demo/: the demo driver
#                   builds against cedarx, and both runtimes agree with their references on the
#                   example (a MISMATCH exits with status 2)
#
# Environment (optional unless marked):
#   VERIFY_LOGS   directory for the logs (default /tmp/verif)
#   AENEAS_DIR    (required) the Aeneas checkout with its charon/, at the pinned revisions
#   VERUS         the verus binary (default: `verus` on PATH)
#   VERUS_Z3_PATH a z3 that starts on this host (default: the z3 on PATH; the Z3 bundled with
#                 Verus needs a newer glibc)
#   CEDAR_BENCHMARKING_CORPUS the corpus/ directory of cedar-benchmarking (in cedar-spec), and
#   CEDAR_EXAMPLES a checkout of cedar-examples (its cedar-example-use-cases/ are fixtures);
#                 cargo-cedarx-integration fails without them, since its differential tests
#                 expect all the cases (`fixture::EXPECTED_BENCH_CASES`)
#
# If a Lake build stops with "failed to read file '...olean', incompatible header", the cached
# oleans of that package were built by another Lean. The script prints the directory to delete
# (a `.lake/build` under a package of cedarx/verif/.lake/packages, or the package's own); delete
# it and run the script again. Nothing else needs to be deleted.
set -uo pipefail

repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
logs="${VERIFY_LOGS:-/tmp/verif}"
export AENEAS_DIR="${AENEAS_DIR:?set AENEAS_DIR to the Aeneas checkout at the revision cedarx/verif/lakefile.lean pins (.github/workflows/nightly.yml builds it)}"
export VERUS="${VERUS:-verus}"
export CEDARC="$repo/cedarc/target/release/cedarc"
export CEDARC_LEAN="$repo/spec/.lake/build/bin/cedarc"
skip_extract=0; skip_tests=0
for a in "$@"; do
  case "$a" in
    --skip-extract) skip_extract=1 ;;
    --skip-tests) skip_tests=1 ;;
    *) echo "usage: $0 [--skip-extract] [--skip-tests]" >&2; exit 2 ;;
  esac
done
mkdir -p "$logs"

# The shell exports the Lean libraries of one toolchain; Lake reads the toolchain from each
# package's lean-toolchain, so these must not be set.
lake_env() { env -u DYLD_LIBRARY_PATH -u LD_LIBRARY_PATH -u LEAN_LIB_DIR "$@"; }

fail() {
  local name="$1" log="$2"
  printf 'FAIL %-14s see %s\n' "$name" "$log"
  tail -n 25 "$log" | cut -c1-240
  if grep -q 'incompatible header' "$log" 2>/dev/null; then
    echo "The cached oleans are from another Lean. Delete the build directory of the package in the"
    echo "message above (the path up to '.lake/build'), then run this script again:"
    grep -o "failed to read file '[^']*\.lake/build" "$log" | sed "s/failed to read file '//" | sort -u
  fi
  exit 1
}
ok() { printf 'ok   %-14s %s\n' "$1" "$2"; }

# run NAME LOG CMD...: run CMD in the current directory, output to $logs/LOG.log (named in $LOG).
run() {
  local name="$1"; LOG="$logs/$2.log"; shift 2
  if ! "$@" > "$LOG" 2>&1; then fail "$name" "$LOG"; fi
}

jobs_of() { grep -o 'Build completed successfully ([0-9]* jobs)' "$1" | tail -n 1 | grep -o '[0-9]* jobs'; }

# 1 toolchains
toolchains=$(cat "$repo"/spec/lean-toolchain "$repo"/cedar-common/verif/lean-toolchain "$repo"/cedarx/verif/lean-toolchain "$repo"/cedarz/verif/lean-toolchain "$repo"/cedarc/verif/lean-toolchain "$repo"/verif/lean-toolchain | sort -u)
[ "$(echo "$toolchains" | wc -l)" = 1 ] || { echo "FAIL toolchains     the Lake packages pin different Lean versions:"; echo "$toolchains"; exit 1; }
if [ "$skip_extract" = 0 ]; then
  pin=$(grep -oE '"[0-9a-f]{40}"' "$repo/cedarx/verif/lakefile.lean" | head -n 1 | tr -d '"')
  have=$(git -C "$AENEAS_DIR" rev-parse HEAD 2>/dev/null || echo none)
  [ "$pin" = "$have" ] || { echo "FAIL toolchains     $AENEAS_DIR is at Aeneas $have; cedarx/verif/lakefile.lean pins $pin (.github/workflows/nightly.yml builds it)"; exit 1; }
  cpin_c=$(grep -oE '"[0-9a-f]{40}"' "$repo/cedarc/verif/lakefile.lean" | head -n 1 | tr -d '"')
  [ "$pin" = "$cpin_c" ] || { echo "FAIL toolchains     cedarc/verif/lakefile.lean pins Aeneas $cpin_c; cedarx/verif/lakefile.lean pins $pin"; exit 1; }
  cpin_v=$(grep -oE '"[0-9a-f]{40}"' "$repo/verif/lakefile.lean" | head -n 1 | tr -d '"')
  [ "$pin" = "$cpin_v" ] || { echo "FAIL toolchains     verif/lakefile.lean pins Aeneas $cpin_v; cedarx/verif/lakefile.lean pins $pin"; exit 1; }
  cpin=$(tail -n 1 "$AENEAS_DIR/charon-pin")
  chave=$(git -C "$AENEAS_DIR/charon" rev-parse HEAD 2>/dev/null || echo none)
  [ "$cpin" = "$chave" ] || { echo "FAIL toolchains     Charon in $AENEAS_DIR is at $chave; charon-pin names $cpin"; exit 1; }
fi
ok toolchains "$toolchains; Aeneas and Charon at their pins"

# 2 spec
cd "$repo/spec"
run spec spec-lake lake_env lake build; ok spec "$(jobs_of "$LOG")"

# 3 spec-exes
run spec-exes spec-exes lake_env lake build tests cedarc cedarc-dump cedarx-spec cedarz-spec cedarx-proto-check cedarx-schema-check cedarx-template-check
ok spec-exes "$(jobs_of "$LOG")"

# 4 spec-tests
if [ "$skip_tests" = 0 ]; then
  log="$logs/spec-tests.log"
  lake_env lake exe tests > "$log" 2>&1 || fail spec-tests "$log"
  read -r good bad total < <(awk '/TOTAL/ {getline; print $1, $3, $5}' "$log")
  [ "${bad:-1}" = 0 ] && [ "${total:-0}" -gt 0 ] || fail spec-tests "$log"
  ok spec-tests "$good of $total tests pass"
fi

# 5 extract
if [ "$skip_extract" = 0 ]; then
  snap="$(mktemp -d)"; trap 'rm -rf "$snap"' EXIT
  cp -r "$repo/cedarx/verif/CedarxKernel" "$snap/CedarxKernel"; cp -r "$repo/cedarz/verif/CedarzKernel" "$snap/CedarzKernel"
  cp -r "$repo/cedarc/verif/CedarcKernel" "$snap/CedarcKernel"
  cp -r "$repo/cedar-common/verif/CommonKernel" "$snap/CommonKernel"
  run extract extract-common "$repo/cedar-common/verif/scripts/extract.sh"
  run extract extract-cedarx "$repo/cedarx/verif/scripts/extract.sh"
  run extract extract-cedarz "$repo/cedarz/verif/scripts/extract.sh"
  run extract extract-cedarc "$repo/cedarc/verif/scripts/extract.sh"
  if ! diff -r "$snap/CedarxKernel" "$repo/cedarx/verif/CedarxKernel" > "$logs/extract-diff.log" 2>&1 ||
     ! diff -r "$snap/CedarzKernel" "$repo/cedarz/verif/CedarzKernel" >> "$logs/extract-diff.log" 2>&1 ||
     ! diff -r "$snap/CedarcKernel" "$repo/cedarc/verif/CedarcKernel" >> "$logs/extract-diff.log" 2>&1 ||
     ! diff -r "$snap/CommonKernel" "$repo/cedar-common/verif/CommonKernel" >> "$logs/extract-diff.log" 2>&1; then
    echo "FAIL extract        Aeneas gives different files than the ones checked in; they are now in"
    echo "                    cedar-common/verif/CommonKernel, cedarx/verif/CedarxKernel,"
    echo "                    cedarz/verif/CedarzKernel and cedarc/verif/CedarcKernel"
    echo "                    (diff: $logs/extract-diff.log)"
    exit 1
  fi
  ok extract "CommonKernel, cedarx/verif/CedarxKernel, cedarz/verif/CedarzKernel and cedarc/verif/CedarcKernel are what Aeneas gives"
fi

# 6 common-verif, 7 cedarx-verif, 8 cedarz-verif, 9 cedarc-verif, 9a verif
cd "$repo/cedar-common/verif"
run common-verif common-verif-lake lake_env lake build; ok common-verif "$(jobs_of "$LOG")"
cd "$repo/cedarx/verif"
run cedarx-verif cedarx-verif-lake lake_env lake build; ok cedarx-verif "$(jobs_of "$LOG")"
cd "$repo/cedarz/verif"
run cedarz-verif cedarz-verif-lake lake_env lake build; ok cedarz-verif "$(jobs_of "$LOG")"
cd "$repo/cedarc/verif"
run cedarc-verif cedarc-verif-lake lake_env lake build; ok cedarc-verif "$(jobs_of "$LOG")"
cd "$repo/verif"
run verif verif-lake lake_env lake build; ok verif "$(jobs_of "$LOG")"

# 10 no-sorry
cd "$repo"
log="$logs/no-sorry.log"
"$repo/scripts/check_no_sorry.sh" > "$log" 2>&1 || fail no-sorry "$log"
ok no-sorry "$(tail -n 1 "$log")"

# 11 guarantees
log="$logs/guarantees.log"
"$repo/scripts/check_guarantees.sh" > "$log" 2>&1 || fail guarantees "$log"
ok guarantees "$(tail -n 1 "$log")"

# 11a covered-sources
log="$logs/covered-sources.log"
{ "$repo/scripts/check_covered_sources.py" && "$repo/scripts/review_gate.py" selftest; } > "$log" 2>&1 || fail covered-sources "$log"
ok covered-sources "$(head -n 1 "$log")"

# 11b guarantee-lock
log="$logs/guarantee-lock.log"
"$repo/scripts/guarantee_lock.sh" --check > "$log" 2>&1 || fail guarantee-lock "$log"
ok guarantee-lock "$(tail -n 1 "$log")"

# 12 verus-common, 13 verus-cedarx, 14 verus-cedarz, 15 verus-cedarc
verus_count() { grep -o 'verification results:: [0-9]* verified, [0-9]* errors' "$1" | tail -n 1; }
log="$logs/verus-common.log"
"$repo/cedar-common/kernel/verus/verify.sh" > "$log" 2>&1 || fail verus-common "$log"
r=$(verus_count "$log"); [[ "$r" == *" 0 errors" ]] || fail verus-common "$log"
log2="$logs/cargo-common.log"
(cd "$repo/cedar-common/kernel" && cargo test --release) > "$log2" 2>&1 || fail verus-common "$log2"
ok verus-common "${r#verification results:: }; cargo test ok"
log="$logs/verus-cedarx.log"
"$repo/cedarx/kernel/verus/verify.sh" > "$log" 2>&1 || fail verus-cedarx "$log"
r=$(verus_count "$log"); [[ "$r" == *" 0 errors" ]] || fail verus-cedarx "$log"
ok verus-cedarx "${r#verification results:: }"
log="$logs/verus-cedarz.log"
"$repo/cedarz/kernel/verus/verify.sh" > "$log" 2>&1 || fail verus-cedarz "$log"
r=$(verus_count "$log"); [[ "$r" == *" 0 errors" ]] || fail verus-cedarz "$log"
log2="$logs/cedarz-check.log"
"$repo/cedarz/kernel/scripts/check.sh" > "$log2" 2>&1 || fail verus-cedarz "$log2"
ok verus-cedarz "${r#verification results:: }; kernel/scripts/check.sh ok"
log="$logs/verus-cedarc.log"
"$repo/cedarc/kernel/verus/verify.sh" > "$log" 2>&1 || fail verus-cedarc "$log"
r=$(verus_count "$log"); [[ "$r" == *" 0 errors" ]] || fail verus-cedarc "$log"
ok verus-cedarc "${r#verification results:: }"

# 16 docs
cargo_in() { local d="$1"; shift; (cd "$repo/$d" && "$@"); }
log="$logs/docs.log"; : > "$log"
for f in "" cedar experimental; do
  cargo_in cedarx cargo check --features "$f" >> "$log" 2>&1 || fail docs "$log"
done
cargo_in cedarx env RUSTDOCFLAGS="-D warnings" cargo doc --no-deps >> "$log" 2>&1 || fail docs "$log"
cargo_in cedarx env RUSTDOCFLAGS="-D warnings" cargo doc --no-deps --features cedar,experimental >> "$log" 2>&1 || fail docs "$log"
cargo_in cedarz env RUSTDOCFLAGS="-D warnings" cargo doc --no-deps --features cedar >> "$log" 2>&1 || fail docs "$log"
cargo_in cedarc env RUSTDOCFLAGS="-D warnings" cargo doc --no-deps >> "$log" 2>&1 || fail docs "$log"
cargo_in cedarx cargo test --doc >> "$log" 2>&1 || fail docs "$log"
ok docs "cargo check for three feature sets, cargo doc -D warnings for three crates, README doctest"

# 17 rust-cedarc, 18 cargo-cedarx, 19 cargo-cedarz, 20 cargo-cedarc, 21 cargo-cedarx-integration, 22 demo
if [ "$skip_tests" = 0 ]; then
  log="$logs/rust-cedarc.log"
  (cd "$repo/cedarc" && cargo build --release) > "$log" 2>&1 || fail rust-cedarc "$log"
  [ -x "$CEDARC" ] || fail rust-cedarc "$log"
  ok rust-cedarc "$CEDARC"
  for c in cedarx cedarz cedarx-integration; do
    log="$logs/cargo-$c.log"
    # cedarx needs its `internals` and `experimental` features to build the unchecked-path tests;
    # cedarz needs only its `cedar` feature; cedarx-integration has `cedar` and `internals` on, and
    # needs `experimental` and `turbo-memo` for the tests of those features.
    feats=cedar
    [ "$c" = cedarx ] && feats=cedar,internals,experimental
    [ "$c" = cedarx-integration ] && feats=experimental,turbo-memo
    (cd "$repo/$c" && cargo test --release --features "$feats") > "$log" 2>&1 || fail "cargo-$c" "$log"
    n=$(awk '/^test result: ok\./ {p += $4} END {print p + 0}' "$log")
    [ "$n" -gt 0 ] || fail "cargo-$c" "$log"
    ok "cargo-$c" "$n tests pass"
  done
  log="$logs/cargo-cedarc.log"
  (cd "$repo/cedarc" && cargo test --release --workspace) > "$log" 2>&1 || fail cargo-cedarc "$log"
  n=$(awk '/^test result: ok\./ {p += $4} END {print p + 0}' "$log")
  [ "$n" -gt 0 ] || fail cargo-cedarc "$log"
  ok cargo-cedarc "$n tests pass"
  log="$logs/demo.log"
  (cd "$repo/demo" && ./demo.sh build && ITERS=10 ./demo.sh all) > "$log" 2>&1 || fail demo "$log"
  ! grep -q MISMATCH "$log" || fail demo "$log"
  ok demo "demo.sh all agrees with cedar-policy and the Lean spec"
fi

echo "all checks passed (logs in $logs)"
