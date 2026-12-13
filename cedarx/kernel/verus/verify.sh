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

# Verify the kernel crate with Verus. Every function is verified
# (--no-external-by-default): no panic, no arithmetic overflow, termination,
# and the `verus_spec` contracts.
#
# VERUS: the verus binary (default: `verus` on PATH).
# VERUS_Z3_PATH: a z3 that runs on this host (the bundled one needs glibc 2.38;
# default: the z3 on PATH).
# VERIFY_TURBO=0: skip the second run. The second run verifies the crate with the `turbo`
# feature (`src/turbo`, the optimized versions of kernel functions) on; the first run is the
# default build, which does not compile `src/turbo`. Arguments are passed to both runs.
#
# The crate depends on cedar-common-kernel, whose specs Verus imports: the script first
# exports them (`--no-verify`; `../../../cedar-common/kernel/verus/verify.sh` verifies that
# crate).
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
VERUS="${VERUS:-verus}"
export VERUS_Z3_PATH="${VERUS_Z3_PATH:-$(command -v z3)}"
#
# smt.case_split=0: Z3's default case split (3, relevancy-based) does not
# finish on `exec::exec_step`, whose body is one 48-arm match (more than 600M
# rlimit with the default; 3.4M with 0). The option changes only the solver's
# search order, not what is checked.
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
(cd "$work" && "$VERUS" --crate-type=lib --crate-name cedar_common_kernel --no-external-by-default \
   --no-verify --export "$work/cedar_common_kernel.vir" --compile \
   "$here/../../cedar-common/kernel/src/lib.rs" 2>&1 | grep -v GLIBC || true)
[ -f "$work/libcedar_common_kernel.rlib" ] || { echo "could not build cedar-common-kernel for Verus" >&2; exit 1; }
run() {
  "$VERUS" --crate-type=lib --no-external-by-default --smt-option smt.case_split=0 \
    --import cedar_common_kernel="$work/cedar_common_kernel.vir" \
    --extern cedar_common_kernel="$work/libcedar_common_kernel.rlib" -L "$work" \
    "$here/src/lib.rs" "$@" 2>&1 | grep -v GLIBC
}
echo "== default build"
run "$@"
if [ "${VERIFY_TURBO:-1}" != 0 ]; then
  echo "== with the turbo feature"
  run --cfg 'feature="turbo"' "$@"
fi
