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

# Verify the cedarz kernel crate with Verus. Every function is verified
# (--no-external-by-default): no panic, no arithmetic overflow, termination,
# and the `verus_spec` contracts; in particular the two instances of
# `index::Index` (`SimpleIndex`, `FastIndex`) against the trait's spec.
#
# The crate depends on the cedarx kernel, which depends on cedar-common-kernel; Verus imports
# their specs: the script first exports them (`--no-verify`;
# `../../../cedarx/kernel/verus/verify.sh` and `../../../cedar-common/kernel/verus/verify.sh`
# verify those crates).
#
# VERUS: the verus binary (default: `verus` on PATH).
# VERUS_Z3_PATH: a z3 that runs on this host (the bundled one needs glibc 2.38;
# default: the z3 on PATH).
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
VERUS="${VERUS:-verus}"
export VERUS_Z3_PATH="${VERUS_Z3_PATH:-$(command -v z3)}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

(cd "$work" && "$VERUS" --crate-type=lib --crate-name cedar_common_kernel --no-external-by-default \
   --no-verify --export "$work/cedar_common_kernel.vir" --compile \
   "$here/../../cedar-common/kernel/src/lib.rs" 2>&1 | grep -v GLIBC || true)
[ -f "$work/libcedar_common_kernel.rlib" ] || { echo "could not build cedar-common-kernel for Verus" >&2; exit 1; }

(cd "$work" && "$VERUS" --crate-type=lib --crate-name cedarx_kernel --no-external-by-default \
   --no-verify --export "$work/cedarx_kernel.vir" --compile \
   --import cedar_common_kernel="$work/cedar_common_kernel.vir" \
   --extern cedar_common_kernel="$work/libcedar_common_kernel.rlib" -L "$work" \
   "$here/../../cedarx/kernel/src/lib.rs" 2>&1 | grep -v GLIBC || true)
[ -f "$work/libcedarx_kernel.rlib" ] || { echo "could not build the cedarx kernel for Verus" >&2; exit 1; }

"$VERUS" --crate-type=lib --crate-name cedarz_kernel --no-external-by-default \
  --import cedar_common_kernel="$work/cedar_common_kernel.vir" \
  --extern cedar_common_kernel="$work/libcedar_common_kernel.rlib" \
  --import cedarx_kernel="$work/cedarx_kernel.vir" \
  --extern cedarx_kernel="$work/libcedarx_kernel.rlib" -L "$work" \
  "$here/src/lib.rs" "$@" 2>&1 | grep -v GLIBC
