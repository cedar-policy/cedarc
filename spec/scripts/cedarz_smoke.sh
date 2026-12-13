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

# Smoke test of the symbolic VM (cedarz-spec) on four small benchmark cases.
#
#   spec/scripts/cedarz_smoke.sh [<dump-dir>]
#
# <dump-dir> is a BENCH_DUMP directory of the Rust bench: per case,
# <case>/full.cepa, <case>/decision.cepa and <case>/requests/*.pb. Without it, the bench writes
# one into a temporary directory (the bench of `cedarx-integration`).
# Fails on a mismatch with the Lean VM, a fuel exhaustion or a timeout.
set -euo pipefail

spec="$(cd "$(dirname "$0")/.." && pwd)"
bin="$spec/.lake/build/bin/cedarz-spec"
cases=(abac_when acl_scan hierarchy_in scope_eq)
trials=3
requests=3
limit=60

[ -x "$bin" ] || { echo "$bin not found; run 'lake build cedarz-spec' in $spec" >&2; exit 1; }

dump="${1:-}"
if [ -z "$dump" ]; then
  dump="$(mktemp -d)"
  trap 'rm -rf "$dump"' EXIT
  (cd "$spec/../cedarx-integration" && BENCH_DUMP="$dump" BENCH_DUMP_MAX="$requests" \
    cargo run --offline --release --example bench -- 0.01 > /dev/null)
fi

fail=0
for c in "${cases[@]}"; do
  reqs=("$dump/$c"/requests/*.pb)
  for k in full decision; do
    out="$(timeout "$limit" "$bin" "$dump/$c/$k.cepa" "${reqs[@]:0:$requests}" --trials "$trials")" || {
      echo "$c $k: FAILED (exit $?)"; fail=1; continue; }
    if grep -q "MISMATCH" <<< "$out" || ! grep -q "$k .*mismatches 0  out of fuel 0" <<< "$out"; then
      echo "$c $k: FAILED"; echo "$out"; fail=1
    else
      echo "$c $k: ok"
    fi
  done
done
exit "$fail"
