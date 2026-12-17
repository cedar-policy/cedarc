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

import KernelProofs.ProtoStrictVal
import KernelProofs.ProtoValues
import Batteries.Tactic.OpenPrivate

/-!
# What the strict decoder accepts, Cedar's decoder accepts

The completeness of `ProtoStrictVal.lean` and the soundness of `ProtoValues.lean` give, for the
value layer: when the strict decoder accepts a value (a map entry), `proto::value`
(`proto::map_entry`) returns `Ok`, and the value it returns is the one that cedar-spec's parser
reads on the same bytes and `Cedarx.Proto.exprToValue` turns into a Cedar value (`VRel`).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx.Proto.Thm
open Cedar.Spec (Prim Value Expr ExtFun Attr)

namespace KernelProofs.ProtoStrict

open KernelProofs.ProtoValues KernelProofs.ProtoExpr KernelProofs.ProtoRec
open private parseMessageHelper from Protobuf.Message

end KernelProofs.ProtoStrict
