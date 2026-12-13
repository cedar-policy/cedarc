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

# Run `tests/response_digest.rs` of `cedarx-integration` without the turbo features, with `turbo` and
# with `turbo-memo`, and compare the digests of the responses of every fixture request.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../../cedarx-integration"
for f in "" "turbo" "turbo-memo"; do
  CEDARX_DIGEST_OUT="/tmp/cedarx_digest${f:+_${f//-/_}}.txt" \
    cargo test --release ${f:+--features "$f"} --test response_digest -- --nocapture | grep '^responses:'
done
diff /tmp/cedarx_digest.txt /tmp/cedarx_digest_turbo.txt
diff /tmp/cedarx_digest.txt /tmp/cedarx_digest_turbo_memo.txt && echo "digests equal"
