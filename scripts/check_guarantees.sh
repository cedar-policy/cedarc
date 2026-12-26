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

# Check the names that GUARANTEES.md puts in backticks.
#
#   scripts/check_guarantees.sh
#
# Every identifier in backticks must occur in the sources (Lean, Rust, scripts), so a renamed or
# removed theorem or function is found. An identifier that is named like a theorem (a suffix such as
# `_correct`, `_iff`, `_sound`, `_eq`, `_rel`, or the prefixes `end_to_end` and `rust_cedarc_`) must be
# a `theorem` or `lemma` of the Lean packages, or a Verus `proof fn`. A Lean theorem named in the
# document must have a `#print axioms` guard in an `Axioms.lean`. A name with `*` stands for the
# declarations it matches, and at least one must exist. Names are compared by their last `.` segment.
set -euo pipefail
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repo"

lean_dirs=(spec cedar-common/verif cedarx/verif cedarz/verif cedarc/verif verif)
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT

lean_files() { find "${lean_dirs[@]}" -name '*.lean' -not -path '*/.lake/*' -print0; }
last() { sed -E 's/.*\.//'; }

# Lean theorems and lemmas, Verus proof fns, guarded names.
lean_files | xargs -0 grep -hoE '^[[:space:]]*((public|private|protected|nonrec)[[:space:]]+)*(theorem|lemma)[[:space:]]+[A-Za-z_][A-Za-z0-9_.'"'"']*' |
  awk '{print $NF}' | last | sort -u > "$tmp/lean"
grep -rhoE 'proof[[:space:]]+fn[[:space:]]+[A-Za-z_][A-Za-z0-9_]*' --include='*.rs' cedar-common cedarx cedarz cedarc 2>/dev/null |
  awk '{print $NF}' | sort -u > "$tmp/verus"
lean_files | xargs -0 grep -h '#print axioms' | grep -v '^ *--' |
  sed -E 's/.*#print axioms[[:space:]]+([A-Za-z0-9_.'"'"']+).*/\1/' | last | sort -u > "$tmp/guard"
sort -u "$tmp/lean" "$tmp/verus" > "$tmp/thm"

# Every word of the sources, for the existence check.
find "${lean_dirs[@]}" cedar-common cedarx cedarz cedarc scripts docs demo -type f \
  \( -name '*.lean' -o -name '*.rs' -o -name '*.sh' -o -name '*.toml' -o -name '*.py' \) \
  -not -path '*/.lake/*' -not -path '*/target/*' -print0 2>/dev/null |
  xargs -0 grep -hoE '[A-Za-z_][A-Za-z0-9_'"'"']*' | sort -u > "$tmp/words"

grep -oE '`[A-Za-z_][A-Za-z0-9_.'"'"'*]*`' GUARANTEES.md | tr -d '`' | sort -u > "$tmp/names"

theorem_like='(_correct|_correct_t|_iff|_sound|_complete|_eq|_rel|_wrongKind)$|^end_to_end|^rust_cedarc_|^cedarc_cedarx_|^overlay_agrees'
bad=0
complain() { echo "GUARANTEES.md: \`$1\` $2"; bad=$((bad + 1)); }

n=0
while read -r name; do
  n=$((n + 1))
  short="${name##*.}"
  if [[ "$short" == *'*'* ]]; then
    re="^${short//\*/.*}\$"
    if ! grep -qE "$re" "$tmp/thm" && ! grep -qE "$re" "$tmp/words"; then complain "$name" "matches no declaration"; fi
    if [[ "$short" =~ $theorem_like ]]; then
      while read -r t; do grep -qxF "$t" "$tmp/guard" || complain "$t" "(matched by \`$name\`) is a Lean theorem without an \`#print axioms\` guard"; done < <(grep -E "$re" "$tmp/lean")
    fi
    continue
  fi
  [ -n "$short" ] && [[ "$short" != _* ]] || continue
  if [ "$short" != bv_decide ] && ! grep -qxF "$short" "$tmp/words"; then complain "$name" "does not occur in the sources"; continue; fi
  if grep -qxF "$short" "$tmp/thm"; then
    if [[ "$short" == *_* || "$short" =~ [A-Z] ]] && grep -qxF "$short" "$tmp/lean" && ! grep -qxF "$short" "$tmp/guard"; then
      complain "$name" "is a Lean theorem without an \`#print axioms\` guard"
    fi
  elif [[ "$short" =~ $theorem_like ]]; then
    complain "$name" "is named like a theorem, and is not a theorem, lemma or Verus proof fn"
  fi
done < "$tmp/names"

# The tags of §7 and the sections of guarantees/manifest.txt are the same set.
sed -n '/^## 7\./,$p' GUARANTEES.md | grep -oE '^- \[[A-Z0-9-]+\]' | sed -E 's/^- \[(.*)\]$/\1/' | sort -u > "$tmp/doc_tags"
grep -oE '^\[[A-Z0-9-]+\]' guarantees/manifest.txt | sed -E 's/^\[(.*)\]$/\1/' | sort -u > "$tmp/manifest_tags"
while read -r t; do complain "[$t]" "is a tag of §7 and has no section in guarantees/manifest.txt"; done < <(comm -23 "$tmp/doc_tags" "$tmp/manifest_tags")
while read -r t; do complain "[$t]" "is a section of guarantees/manifest.txt and not a tag of §7"; done < <(comm -13 "$tmp/doc_tags" "$tmp/manifest_tags")

if [ "$bad" != 0 ]; then echo "$bad problem(s)"; exit 1; fi
echo "$n names checked; $(grep -cxFf "$tmp/thm" "$tmp/names" || true) are theorems"
