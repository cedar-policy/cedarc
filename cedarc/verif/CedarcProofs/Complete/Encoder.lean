/-
 Copyright Cedar Contributors

 Licensed under the Apache License, Version 2.0 (the "License");
 you may not use this file except in compliance with the License.
 You may obtain a copy of the License at

      https://www.apache.org/licenses/LICENSE-2.0

 Unless required by applicable law or agreed to in writing, software
 distributed under the License is distributed on an "AS IS" BASIS,
 WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 See the License for the specific language governing permissions and
 limitations under the License.
-/
import CedarcProofs.Complete.Defs
import CedarcProofs.Complete.Encoder.Wire
import CedarcProofs.Complete.Encoder.Prog
import CedarcProofs.Complete.Encoder.CompJumps
import CedarcProofs.Complete.Encoder.LeanOk
import CedarcProofs.Complete.Encoder.LinkTypes
import CedarcProofs.Complete.Encoder.ShapeCode

/-!
# Completeness of the encoder part

The modules of `Complete/Encoder/` prove that the Rust expression compiler `compile_expr_acc`,
the assembler `assemble.asm` and the program compiler `prog.compile_prog` return `Ok` when the
Lean compiler succeeds and the measures of the Lean inputs are at most `Usize.max`
(`compile_expr_acc_complete`, `asm_complete` and `compile_prog_complete`, in `CompJumps.lean`);
that the Rust `encode_policy_set` and `links_digest_input` return the bytes of the Lean writer
when these fit in a `Vec` (`encode_policy_set_complete` and `links_digest_input_complete`, in
`Wire.lean`); and that the Lean writers succeed on the policy sets that the Lean compiler returns
(`LeanOk.lean`, `LeanSet.lean`, `LeanWire.lean`, `LinkTypes.lean` and the `Shape*.lean`
modules). This module imports them.
-/
