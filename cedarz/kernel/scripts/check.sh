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

# The checks of docs/symbolic-vm-design.md §12.3 that keep the argument linking the
# Verus and the Lean proofs from breaking silently. Run from anywhere; exits non-zero on
# the first failure. The other two checks are in ../../verif/scripts/extract.sh (the
# translated `run_sym` takes the `Index` instance; `FastIndex` is never translated) and in
# ../../tests/differential.rs (M and F give the same leaves).
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
src="$here/src"
fail() { echo "check.sh: $*" >&2; exit 1; }

# 1. Parametricity of the shared code: outside index.rs, no module names an instance of
#    `Index` or a map type, or inspects a type parameter, and nothing is `unsafe`.
for f in "$src"/term.rs "$src"/reduce.rs "$src"/fold.rs "$src"/input.rs "$src"/vm.rs; do
  if grep -nE 'SimpleIndex|FastIndex|HashMap|BTreeMap|TypeId|\bAny\b|type_name|size_of|specialization|unsafe' "$f"; then
    fail "$(basename "$f") names a concrete index or inspects a type parameter"
  fi
done
grep -q '^#!\[forbid(unsafe_code)\]' "$src/lib.rs" || fail "lib.rs does not forbid unsafe code"

# 2. One VM: the worklist is taken from in `run_sym` only, and the cedarz API calls no
#    other function of `vm` that steps states.
[ "$(grep -c 'wl.pop()' "$src/vm.rs")" = 1 ] || fail "the worklist is popped outside run_sym"
grep -B200 'wl.pop()' "$src/vm.rs" | grep -q '^pub fn run_sym' || fail "the worklist pop is not in run_sym"
if grep -nE 'vm::(step|round|merge_all|step_i|insert_by_pc)' "$here/../src"/*.rs; then
  fail "the cedarz API calls a step of the VM other than run_sym"
fi

# 3. The two statements of the spec agree clause by clause: the methods of the trait in Rust,
#    the fields of the translated structure and the clauses of the Lean spec are the same.
rust=$(awk '/^pub trait Index/,/^}/' "$src/index.rs" | grep -oE '^\s*fn [a-z_]+' | awk '{print $2}' | sort | tr '\n' ' ')
lean_fields=$(awk '/^structure index.Index/,/^$/' "$here/../verif/CedarzKernel/Types.lean" \
  | grep -oE '^  [a-z_]+ :' | awk '{print $1}' | sort | tr '\n' ' ')
lean_spec=$(awk '/^structure IndexSpec/,/^$/' "$here/../verif/CedarzProofs/IndexSpec.lean" \
  | grep -oE '^  [a-z_]+ :' | awk '{print $1}' | sort | tr '\n' ' ')
[ "$rust" = "$lean_fields" ] || fail "trait methods ($rust) and translated fields ($lean_fields) differ"
[ "$rust" = "$lean_spec" ] || fail "trait methods ($rust) and Lean spec clauses ($lean_spec) differ"
for m in $rust; do
  awk '/^pub trait Index/,/^}/' "$src/index.rs" | grep -q "Spec clause \`$m\`" \
    || fail "the Verus spec of $m does not name its clause"
done

echo "check.sh: ok"
