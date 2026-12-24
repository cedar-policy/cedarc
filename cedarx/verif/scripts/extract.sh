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

# Translate the kernel crate (../kernel) to Lean with Charon and Aeneas, into
# CedarxKernel/{Types,Funs}.lean. CedarxKernel/FunsExternal.lean (the models of the
# standard-library functions Aeneas has no model for) is hand-written; the
# script checks that it defines every function Aeneas lists as external.
#
# The translation calls the extension parsers of cedar-common-kernel. Aeneas re-emits the
# types of that crate it uses and lists its functions as external; the script drops the
# types from Types.lean (they come from `CommonKernel.Types` of ../../cedar-common/verif) and
# checks that every external function is defined, either by ../../cedar-common/verif
# (`CommonKernel.Funs`) or by CedarxKernel/FunsExternal.lean.
#
# Needs `charon` and `aeneas` on PATH, or AENEAS_DIR pointing at a build of
# https://github.com/AeneasVerif/aeneas at the revision pinned in lakefile.lean
# (charon in $AENEAS_DIR/charon/bin, aeneas in $AENEAS_DIR/bin).
set -euo pipefail
# Aeneas peaks near 12 GB on this crate with OCaml's default GC; o=40 (a
# smaller space overhead) keeps it there instead of letting the heap grow
# until the OOM killer stops it.
export OCAMLRUNPARAM="${OCAMLRUNPARAM:-o=40}"

here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
common="$here/../../cedar-common/verif"
if [ -n "${AENEAS_DIR:-}" ]; then export PATH="$AENEAS_DIR/charon/bin:$AENEAS_DIR/bin:$PATH"; fi
command -v charon >/dev/null || { echo "charon not found (set AENEAS_DIR)" >&2; exit 1; }
command -v aeneas >/dev/null || { echo "aeneas not found (set AENEAS_DIR)" >&2; exit 1; }

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

(cd "$here/../kernel" && charon cargo --preset=aeneas \
   --start-from cedarx_kernel::exec::exec \
   --start-from cedarx_kernel::prog::verify \
   --start-from cedarx_kernel::prog::fuse_program \
   --start-from cedarx_kernel::decode::decode_program \
   --start-from cedarx_kernel::pack::pack_value \
   --start-from cedarx_kernel::pack::pack_record \
   --start-from cedarx_kernel::authz::is_authorized \
   --start-from cedarx_kernel::authz::is_authorized_many \
   --start-from cedarx_kernel::authz::decide \
   --start-from cedarx_kernel::links::link_index \
   --start-from cedarx_kernel::links::link_holds \
   --start-from cedarx_kernel::index::SortedIndex::check \
   --start-from cedarx_kernel::index::index_entity \
   --start-from cedarx_kernel::index::index_entity_hint \
   --start-from cedarx_kernel::artifact::decode_policy_set \
   --start-from cedarx_kernel::exec::exec_prog \
   --start-from cedarx_kernel::build_index::build_index \
   --start-from cedarx_kernel::proto::load_entities \
   --start-from cedarx_kernel::proto::load_request \
   --start-from cedarx_kernel::schema::decode_schema \
   --start-from cedarx_kernel::schema::check_request \
   --start-from cedarx_kernel::schema::check_entities \
   --start-from cedarx_kernel::overlay::overlaid_entity \
   --start-from cedarx_kernel::overlay::prepare_overlay \
   --start-from cedarx_kernel::overlay::check_overlay \
   --start-from cedarx_kernel::slice::slice_program \
   --start-from cedarx_kernel::slice::slice_matches \
   --start-from cedarx_kernel::slice::slice_hier_matches \
   --start-from cedarx_kernel::exec::exec_prog_f \
   --start-from cedarx_kernel::authz::is_authorized_f \
   --start-from cedarx_kernel::schema::find_action_sorted \
   --start-from cedarx_kernel::actions::checked_hier_matches \
   --start-from cedarx_kernel::actions::check_store \
   --start-from cedarx_kernel::schema::check_entity_closed \
   --start-from '{impl cedarx_kernel::exec::Entities for cedarx_kernel::actions::WithActions<_>}' \
   --dest-file "$work/cedarxKernel.llbc")
aeneas -backend lean "$work/cedarxKernel.llbc" -split-files -loops-to-rec -dest "$work/out" 2>&1 \
  | sed 's/\x1b\[[0-9;?]*[a-zA-Z]//g' | tr '\r' '\n' | tee "$work/log" | grep -E "Error|Warn|Generated" || true
if grep -q "Error" "$work/log"; then
  echo "aeneas reported errors; CedarxKernel/ not updated" >&2
  exit 1
fi
# Drop the re-emitted cedar-common-kernel types; import them from ../../cedar-common/verif.
python3 - "$work/out/Types.lean" <<'EOF'
import re, sys
p = sys.argv[1]
s = open(p).read()
head, sep, body = s.partition('namespace cedarx_kernel\n')
chunks = re.split(r'\n(?=/-- )', body)
kept = [c for c in chunks
        if not re.match(r'/-- (Trait declaration: )?\[cedar_common_kernel::', c)]
s = head.replace('public import Aeneas\n', 'public import Aeneas\npublic import CommonKernel.Types\n') \
    + sep + '\n'.join(kept)
open(p, 'w').write(s)
EOF
mkdir -p "$here/CedarxKernel"
# The source paths of crates outside the kernel are absolute; write them from the repository root.
repo="$(cd "$here/../.." && pwd)"
repo_phys="$(cd "$here/../.." && pwd -P)"
sed -i -e "s|Source: '$repo/|Source: '|" -e "s|Source: '$repo_phys/|Source: '|" "$work/out/Types.lean" "$work/out/Funs.lean"
cp "$work/out/Types.lean" "$work/out/Funs.lean" "$here/CedarxKernel/"
# Aeneas leaves a space at the end of some wrapped lines.
sed -i 's/[[:space:]]*$//' "$here/CedarxKernel/Types.lean" "$here/CedarxKernel/Funs.lean"
# The loop of `prog::heights` repeats its body once per constructor of `Op`
# (one copy per `if let`), which takes more than the default 1000000
# heartbeats to elaborate.
sed -i 's|^/-- \[cedarx_kernel::prog::heights\]: loop 0:|set_option maxHeartbeats 4000000 in\n&|' \
  "$here/CedarxKernel/Funs.lean"
grep -q '^set_option maxHeartbeats 4000000 in$' "$here/CedarxKernel/Funs.lean" || {
  echo "CedarxKernel/Funs.lean: the loop of prog::heights was not found" >&2; exit 1; }
for name in $(grep -A1 '^axiom' "$work/out/FunsExternal_Template.lean" | grep '^axiom' | awk '{print $2}'); do
  short="${name#cedar_common_kernel.}"
  grep -q "def $name\b" "$here/CedarxKernel/FunsExternal.lean" && continue
  [ "$short" != "$name" ] && grep -qE "def $short\b" "$common/CommonKernel/Funs.lean" && continue
  echo "CedarxKernel/FunsExternal.lean has no definition of $name" >&2; exit 1
done
echo "CedarxKernel/ updated"
