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

# Translate the crate cedar-common-kernel (../kernel) to Lean with Charon and Aeneas, into
# CommonKernel/{Types,Funs}.lean. CommonKernel/{Types,Funs}External.lean (the models of the
# standard-library types and functions Aeneas has no model for) are hand-written; the script
# checks that they define every type and function Aeneas lists as external.
# Copied from cedarc/verif/scripts/extract.sh.
#
# Needs `charon` and `aeneas` on PATH, or AENEAS_DIR pointing at a build of
# https://github.com/AeneasVerif/aeneas at the revision pinned in lakefile.lean
# (charon in $AENEAS_DIR/charon/bin, aeneas in $AENEAS_DIR/bin).
set -euo pipefail
export OCAMLRUNPARAM="${OCAMLRUNPARAM:-o=40}"

here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
if [ -n "${AENEAS_DIR:-}" ]; then export PATH="$AENEAS_DIR/charon/bin:$AENEAS_DIR/bin:$PATH"; fi
command -v charon >/dev/null || { echo "charon not found (set AENEAS_DIR)" >&2; exit 1; }
command -v aeneas >/dev/null || { echo "aeneas not found (set AENEAS_DIR)" >&2; exit 1; }

starts=(
  cedar_common_kernel::ext::decimal::parse
  cedar_common_kernel::ext::ipaddr::ip
  cedar_common_kernel::ext::ipaddr::ip_fields
  cedar_common_kernel::ext::datetime::parse
  cedar_common_kernel::ext::datetime::duration_parse
)
args=()
for s in "${starts[@]}"; do args+=(--start-from "$s"); done

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

# The name of the .llbc file gives the module prefix (`CommonKernel.Types`, ...).
(cd "$here/../kernel" && charon cargo --preset=aeneas "${args[@]}" \
   --dest-file "$work/commonKernel.llbc")
aeneas -backend lean "$work/commonKernel.llbc" -split-files -loops-to-rec -dest "$work/out" 2>&1 \
  | sed 's/\x1b\[[0-9;?]*[a-zA-Z]//g' | tr '\r' '\n' | tee "$work/log" | grep -E "Error|Warn|Generated" || true
if grep -q "Error" "$work/log"; then
  echo "aeneas reported errors; CommonKernel/ not updated" >&2
  exit 1
fi
mkdir -p "$here/CommonKernel"
# The source paths of crates outside the kernel are absolute; write them from the repository root.
repo="$(cd "$here/../.." && pwd)"
repo_phys="$(cd "$here/../.." && pwd -P)"
sed -i -e "s|Source: '$repo/|Source: '|" -e "s|Source: '$repo_phys/|Source: '|" "$work/out/Types.lean" "$work/out/Funs.lean"
cp "$work/out/Types.lean" "$work/out/Funs.lean" "$here/CommonKernel/"
# Aeneas leaves a space at the end of some wrapped lines.
sed -i 's/[[:space:]]*$//' "$here/CommonKernel/Types.lean" "$here/CommonKernel/Funs.lean"
for kind in Types Funs; do
  if [ -f "$work/out/${kind}External_Template.lean" ]; then
    for name in $(grep '^axiom' "$work/out/${kind}External_Template.lean" | awk '{print $2}'); do
      grep -q "def $name\b" "$here/CommonKernel/${kind}External.lean" || {
        echo "CommonKernel/${kind}External.lean has no definition of $name" >&2; exit 1; }
    done
  fi
done
echo "CommonKernel/ updated"
