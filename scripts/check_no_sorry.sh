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

# Fail if the sources of the Lean packages use `sorry`, `admit`, `native_decide` or declare an
# `axiom`, outside comments. Prints each hit as file:line: text, and the number of files checked.
set -uo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
dirs=(spec cedar-common/verif cedarx/verif cedarz/verif cedarc/verif verif)
hits=$(find "${dirs[@]}" -name '*.lean' -not -path '*/.lake/*' -print0 | sort -z | xargs -0 awk '
  FNR == 1 { depth = 0 }
  {
    line = $0; out = ""
    while (length(line) > 0) {
      if (depth > 0) {
        i = index(line, "-/"); j = index(line, "/-")
        if (i == 0 && j == 0) line = ""
        else if (j > 0 && (i == 0 || j < i)) { depth++; line = substr(line, j + 2) }
        else { depth--; line = substr(line, i + 2) }
      } else {
        i = index(line, "/-"); k = index(line, "--")
        if (k > 0 && (i == 0 || k < i)) { out = out substr(line, 1, k - 1); line = "" }
        else if (i > 0) { out = out substr(line, 1, i - 1); depth = 1; line = substr(line, i + 2) }
        else { out = out line; line = "" }
      }
    }
    if (out ~ /(^|[^A-Za-z_.])(sorry|admit|native_decide)([^A-Za-z_]|$)/ || out ~ /^[ \t]*(private[ \t]+|protected[ \t]+)?axiom[ \t]/)
      print FILENAME ":" FNR ": " $0
  }')
if [ -n "$hits" ]; then
  echo "$hits"
  exit 1
fi
echo "no sorry, admit, native_decide or axiom in $(find "${dirs[@]}" -name '*.lean' -not -path '*/.lake/*' | wc -l) Lean files"
