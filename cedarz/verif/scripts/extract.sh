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

# Translate the cedarz kernel crate (../kernel) to Lean with Charon and Aeneas, into
# CedarzKernel/{Types,Funs}.lean. CedarzKernel/FunsExternal.lean (the models of the
# standard-library functions Aeneas has no model for) is hand-written.
#
# The translation calls the cedarx kernel. Aeneas re-emits the cedarx types it uses and
# lists the cedarx functions as external; the script drops the types from Types.lean (they
# come from `CedarxKernel.Types` of ../../cedarx/verif) and checks that every external function is
# defined, either by ../../cedarx/verif (`CedarxKernel.Funs`, `CedarxKernel.FunsExternal`) or by
# CedarzKernel/FunsExternal.lean. Lean then checks that the names and types agree.
#
# It also checks that the VM stays generic (docs/symbolic-vm-design.md §12.3): Charon starts
# from the generic `run_sym`, and the translated `run_sym` must take the `Index` instance as a
# parameter.
#
# Needs `charon` and `aeneas` on PATH, or AENEAS_DIR pointing at a build of
# https://github.com/AeneasVerif/aeneas at the revision pinned in lakefile.lean
# (charon in $AENEAS_DIR/charon/bin, aeneas in $AENEAS_DIR/bin).
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cedarx="$here/../../cedarx/verif"
if [ -n "${AENEAS_DIR:-}" ]; then export PATH="$AENEAS_DIR/charon/bin:$AENEAS_DIR/bin:$PATH"; fi
command -v charon >/dev/null || { echo "charon not found (set AENEAS_DIR)" >&2; exit 1; }
command -v aeneas >/dev/null || { echo "aeneas not found (set AENEAS_DIR)" >&2; exit 1; }

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

# The name of the .llbc file gives the module prefix (`CedarzKernel.Types`, ...).
(cd "$here/../kernel" && charon cargo --preset=aeneas \
   --start-from cedarz_kernel::vm::run_sym \
   --start-from cedarz_kernel::term::new_terms \
   --start-from cedarz_kernel::input::add_entity \
   --start-from '{impl cedarz_kernel::index::Index for cedarz_kernel::index::SimpleIndex}' \
   --dest-file "$work/cedarzKernel.llbc")
aeneas -backend lean "$work/cedarzKernel.llbc" -split-files -loops-to-rec -dest "$work/out" 2>&1 \
  | sed 's/\x1b\[[0-9;?]*[a-zA-Z]//g' | tr '\r' '\n' | tee "$work/log" | grep -E "Error|Warn|Generated" || true
if grep -q "Error" "$work/log"; then
  echo "aeneas reported errors; CedarzKernel/ not updated" >&2
  exit 1
fi

# The VM is generic: `run_sym` takes the instance of `Index`.
grep -A2 '^def vm.run_sym$' "$work/out/Funs.lean" | grep -q 'indexIndexInst : index.Index I' || {
  echo "the translated run_sym does not take the Index instance as a parameter" >&2; exit 1; }
# FastIndex (HashMap) is never translated.
if grep -q 'FastIndex\|HashMap' "$work/out/Funs.lean" "$work/out/Types.lean"; then
  echo "the translation reaches FastIndex or HashMap" >&2; exit 1
fi

# Drop the re-emitted cedarx types; import them from ../../cedarx/verif.
python3 - "$work/out/Types.lean" <<'EOF'
import re, sys
p = sys.argv[1]
s = open(p).read()
head, sep, body = s.partition('namespace cedarz_kernel\n')
chunks = re.split(r'\n(?=/-- )', body)
kept = [c for c in chunks
        if not re.match(r'/-- (Trait declaration: )?\[cedarx_kernel::', c)]
s = head.replace('public import Aeneas\n', 'public import Aeneas\npublic import CedarxKernel.Types\n') \
    + sep + '\n'.join(kept)
open(p, 'w').write(s)
EOF

mkdir -p "$here/CedarzKernel"
# The source paths of crates outside the kernel are absolute; write them from the repository root.
repo="$(cd "$here/../.." && pwd)"
repo_phys="$(cd "$here/../.." && pwd -P)"
sed -i -e "s|Source: '$repo/|Source: '|" -e "s|Source: '$repo_phys/|Source: '|" "$work/out/Types.lean" "$work/out/Funs.lean"
cp "$work/out/Types.lean" "$work/out/Funs.lean" "$here/CedarzKernel/"

# The cedarx constants: Aeneas declares an external constant as `axiom c : Result T` and
# binds it with `←`; the translation of cedarx defines it as a value (`def c : T`). Bind the
# value with `:=`, after checking that cedarx defines it so.
for name in $(grep -A1 '^@\[rust_const' "$work/out/FunsExternal_Template.lean" | grep '^axiom' | awk '{print $2}'); do
  short="${name#cedarx_kernel.}"
  grep -qE "def $short : " "$cedarx/CedarxKernel/Funs.lean" || {
    echo "../../cedarx/verif/CedarxKernel/Funs.lean defines no value $short" >&2; exit 1; }
  python3 - "$here/CedarzKernel/Funs.lean" "$name" <<'EOF'
import re, sys
p, n = sys.argv[1], sys.argv[2]
s = open(p).read()
s = re.sub(r'(let \w+) ←(\s*)' + re.escape(n) + r'\b', r'\1 :=\2' + n, s)
if re.search(r'←\s*' + re.escape(n) + r'\b', s):
    sys.exit('a use of ' + n + ' is not a let binding')
open(p, 'w').write(s)
EOF
done
for name in $(grep -A1 '^axiom' "$work/out/FunsExternal_Template.lean" | grep '^axiom' | awk '{print $2}'); do
  short="${name#cedarx_kernel.}"
  if grep -qE "def $name\b" "$here/CedarzKernel/FunsExternal.lean"; then continue; fi
  if [ "$short" != "$name" ] && grep -qE "def $short\b" "$cedarx/CedarxKernel/Funs.lean" "$cedarx/CedarxKernel/FunsExternal.lean"; then continue; fi
  if grep -qE "def $name\b" "$cedarx/CedarxKernel/FunsExternal.lean"; then continue; fi
  echo "no definition of $name (CedarzKernel/FunsExternal.lean or ../../cedarx/verif/CedarxKernel)" >&2
  exit 1
done
echo "CedarzKernel/ updated"
