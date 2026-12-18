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

# Check that `guarantee-lock` changes the lock when the meaning of a guarantee changes, and only then.
#
#   scripts/test_guarantee_lock.sh
#
# A small Lean package (`Mini.Impl`: an implementation, `Mini.Spec`: definitions and theorems) is
# compiled in several variants. The lock of each variant is compared with the lock of the base:
#   unchanged: the body of an implementation function, a proof, the name of a bound variable,
#              comments and layout;
#   changed:   a hypothesis added to a statement, the body of a specification definition, a limit
#              (a definition that is not a function) of the implementation, an implementation
# Needs `lake build guarantee-lock` in spec/, and `lean` on the PATH or in `lake env`.
set -euo pipefail
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
tool="$repo/spec/.lake/build/bin/guarantee-lock"
[ -x "$tool" ] || { echo "build spec/.lake/build/bin/guarantee-lock first (cd spec && lake build guarantee-lock)"; exit 1; }
lean_bin="$(cd "$repo/spec" && lake env which lean)"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT

cat > "$tmp/manifest.txt" <<'EOF'
repo-roots Mini
impl-modules Mini.Impl
package mini import Mini.Spec
[T]
mini Mini.t_stmt
mini Mini.t_good
mini Mini.t_run
mini Mini.t_limit
EOF

# write_variant DIR IMPL_F IMPL_LIMIT SPEC_GOOD STMT_HYP PROOF NAME LAYOUT
write_variant() {
  local d="$1" f="$2" limit="$3" good="$4" hyp="$5" proof="$6" nm="$7" cm="$8"
  mkdir -p "$d/Mini"
  cat > "$d/Mini/Impl.lean" <<EOF
$cm
def run (n : Nat) : Nat := $f
def limit : Nat := $limit
EOF
  cat > "$d/Mini/Spec.lean" <<EOF
import Mini.Impl
namespace Mini
$cm
def Good (n : Nat) : Prop := $good
theorem t_stmt ($nm : Nat) $hyp : Good $nm → Good $nm := by $proof
theorem t_good (n : Nat) : Good n → n ≤ limit + 1 := by intro h; unfold Good at h; omega
theorem t_run (n : Nat) (h : n ≤ limit) : run n ≤ limit + 1 := by unfold run; omega
theorem t_limit (n : Nat) (h : n ≤ limit) : n ≤ limit := h
end Mini
EOF
  (cd "$d" && "$lean_bin" --root=. -o Mini/Impl.olean Mini/Impl.lean \
    && LEAN_PATH="$d" "$lean_bin" --root=. -o Mini/Spec.olean Mini/Spec.lean) >"$d/build.log" 2>&1 \
    || { cat "$d/build.log"; return 1; }
  (cd "$d" && PATH="$(dirname "$lean_bin"):$PATH" LEAN_PATH="$d" "$tool" lock "$tmp/manifest.txt" mini "$d/lock.txt")
}

base_f='n + 1'; base_limit='10'; base_good='n ≤ limit'
mk() { write_variant "$tmp/$1" "$2" "$3" "$4" "$5" "$6" "$7" "$8"; }

mk base      "$base_f"  "$base_limit" "$base_good"       ''            'exact id' n  '-- v0'
mk impl_body '1 + n'    "$base_limit" "$base_good"       ''            'exact id' n  '-- v0'
mk proof     "$base_f"  "$base_limit" "$base_good"       ''            'intro h; exact h' n '-- v0'
mk rename    "$base_f"  "$base_limit" "$base_good"       ''            'exact id' m  '-- v0'
mk comment   "$base_f"  "$base_limit" "$base_good"       ''            'exact id' n  '-- v1, a different comment'
mk hyp       "$base_f"  "$base_limit" "$base_good"       '(h0 : n = 0)' 'exact id' n  '-- v0'
mk good      "$base_f"  "$base_limit" 'n ≤ limit + 1'    ''            'exact id' n  '-- v0'
mk limit     "$base_f"  '11'          "$base_good"       ''            'exact id' n  '-- v0'

fail=0
same() { if cmp -s "$tmp/base/lock.txt" "$tmp/$1/lock.txt"; then echo "ok   $1: lock unchanged"; else echo "FAIL $1: lock changed"; diff "$tmp/base/lock.txt" "$tmp/$1/lock.txt" | head -5; fail=1; fi; }
differs() { if cmp -s "$tmp/base/lock.txt" "$tmp/$1/lock.txt"; then echo "FAIL $1: lock unchanged"; fail=1; else echo "ok   $1: lock changed"; fi; }
same impl_body; same proof; same rename; same comment
differs hyp; differs good; differs limit
[ "$fail" = 0 ] || exit 1
echo "all variants behave as expected"
