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

# Verify the cedar-common-kernel crate with Verus. Every function is verified
# (--no-external-by-default): no panic, no arithmetic overflow, termination,
# and the `verus_spec` contracts. Copied from cedarc/kernel/verus/verify.sh.
#
# VERUS: the verus binary (default: `verus` on PATH).
# VERUS_Z3_PATH: a z3 that runs on this host (the bundled one needs glibc 2.38;
# default: the z3 on PATH).
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
VERUS="${VERUS:-verus}"
export VERUS_Z3_PATH="${VERUS_Z3_PATH:-$(command -v z3)}"
"$VERUS" --crate-type=lib --no-external-by-default "$here/src/lib.rs" "$@" 2>&1 | grep -v GLIBC
