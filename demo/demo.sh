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

# Demo of cedarc, the Cedar policy compiler, and of the two runtimes, cedarx
# (Rust) and cedarx-spec (Lean). See README.md.
#
#   ./demo.sh build [lean]       build cedarc and the Rust demo driver; with `lean`, also cedarx-spec
#   ./demo.sh compile [example]  encode, then compile with cedarc to out/full.cepa and out/decision.cepa
#   ./demo.sh show               the compiled policy sets: hex dump and disassembly
#   ./demo.sh rust [example]     run the requests on cedarx (vs cedar-policy)
#   ./demo.sh lean               run the requests on cedarx-spec (vs the Lean spec); needs `build lean`
#   ./demo.sh all [example]      compile, show, rust, and lean if cedarx-spec is built
#   ./demo.sh tui [large]        the interactive demo; needs only `build`
#
# `example` is a directory with schema.cedarschema, policy.cedar, entities.json
# and requests.json; it defaults to ./example.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$here"   # paths below are relative to demo/
spec=../spec
out=out
cedarc=../cedarc/target/release/cedarc
cedarx_spec="$spec/.lake/build/bin/cedarx-spec"
demo=rust/target/release/demo
iters="${ITERS:-10000}"

step() { printf '\n\033[1m$ %s\033[0m\n' "$*"; }
need() { [[ -x "$1" ]] || { echo "missing $1; run ./demo.sh build" >&2; exit 1; }; }

build() {
  step "cargo build --release (cedarc)"
  (cd ../cedarc && cargo build --release 2>&1 | tail -1)
  step "cargo build --release (demo driver, cedarx)"
  (cd rust && cargo build --release 2>&1 | tail -1)
  if [[ "${1:-}" == lean ]]; then
    step "lake build cedarx-spec"
    (cd "$spec" && lake build cedarx-spec 2>&1 | tail -1)
  fi
}

compile() {
  local ex="${1:-example}"
  need "$cedarc"; need "$demo"
  rm -rf "$out"
  step "cat $ex/policy.cedar"
  cat "$ex/policy.cedar"
  step "demo encode $ex out   # the policies named by @id, and the requests, as protobuf"
  "$demo" encode "$ex" "$out"
  local t0 t1 k
  for k in full decision; do
    step "cedarc --schema $ex/schema.cedarschema --policies out/policies.pb --$k out/$k.cepa"
    t0=$(date +%s%N)
    "$cedarc" --schema "$ex/schema.cedarschema" --policies "$out/policies.pb" "--$k" "$out/$k.cepa"
    t1=$(date +%s%N)
    echo "compiled in $(( (t1 - t0) / 1000000 )) ms"
  done
  ls -l "$out/full.cepa" "$out/decision.cepa"
}

show() {
  need "$demo"
  local k
  step "xxd out/full.cepa | head -16"
  xxd "$out/full.cepa" | head -16
  for k in full decision; do
    step "demo dump out/$k.cepa"
    "$demo" dump "$out/$k.cepa"
  done
}

rust() {
  local ex="${1:-example}"
  need "$demo"
  step "demo run out/full.cepa $ex $iters"
  "$demo" run "$out/full.cepa" "$ex" "$iters"
}

lean() {
  need "$cedarx_spec"
  local k
  for k in full decision; do
    step "cedarx-spec out/$k.cepa out/requests/*.pb --iters $iters"
    "$cedarx_spec" "$out/$k.cepa" "$out"/requests/*.pb --iters "$iters"
  done
}

# The interactive demo. It uses ./example for the first five steps and a larger policy set
# (default ../benches/doc_sharing) for the race, and writes its files to out/tui.
tui() {
  local large="${1:-../benches/doc_sharing}"
  need "$cedarc"; need "$demo"
  mkdir -p "$out/tui"
  "$demo" tui example "$large" "$out/tui" "$cedarc"
}

cmd="${1:-all}"; shift || true
case "$cmd" in
  build) build "$@" ;;
  compile) compile "$@" ;;
  show) show ;;
  rust) rust "$@" ;;
  lean) lean ;;
  tui) tui "$@" ;;
  all) compile "$@"; show; rust "$@"; if [[ -x "$cedarx_spec" ]]; then lean; else echo "(skipping lean: cedarx-spec is not built; ./demo.sh build lean)"; fi ;;
  *) sed -n '2,13p' "$0"; exit 1 ;;
esac
