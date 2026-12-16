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

/-
  CedarxProto.Agree — what is proved about the agreement of `Cedarx.Proto.request` with
  cedar-spec's decoder of the `Request` message.

  `CedarProto`'s decoder of a request is `Message.interpret?` on `Cedar.Spec.Proto.Request`, then
  `Cedar.Spec.Proto.Request.toRequest`. Two of its parts are `partial` definitions, which Lean
  gives no equations: the parser of expressions, `Cedar.Spec.Expr.parseField` (the `Message Expr`
  instance), and `Cedar.Spec.Value.exprToValue`. `Cedarx.Proto.requestWith E V` is the decoder
  with these two as parameters. We prove that `CedarProto`'s decoder is `requestWith` applied
  to `CedarProto`'s own instance and conversion. `Cedarx.Proto.request` is `requestWith`
  applied to the total copies `exprField n` and `exprToValue`. What is left unproved is that
  each copy equals its original.
-/
import CedarxProto.Request

open Proto

namespace Cedarx.Proto

open Cedar.Spec (Expr Value)

/-- The `Message` instance of `CedarProto`'s `Request` is `requestMsgWith` applied to `CedarProto`'s
    `Message Expr`. -/
theorem requestMsgWith_cedarProto :
    requestMsgWith (inferInstance : Message Expr) =
      (inferInstance : Message Cedar.Spec.Proto.Request) := rfl

/-- `CedarProto`'s `toRequest` is `requestOf` applied to `CedarProto`'s `exprToValue`. -/
theorem requestOf_cedarProto :
    Cedar.Spec.Proto.Request.toRequest = requestOf Cedar.Spec.Value.exprToValue := rfl

/-- The decoder of requests of `CedarProto` is `requestWith`, applied to `CedarProto`'s `Message Expr`
    and `exprToValue`. -/
theorem request_cedarProto (b : ByteArray) :
    ((Message.interpret? b : Except String Cedar.Spec.Proto.Request) >>=
        Cedar.Spec.Proto.Request.toRequest) =
      requestWith (inferInstance : Message Expr) Cedar.Spec.Value.exprToValue b := rfl

/-- `Cedarx.Proto.request` is `requestWith`, applied to the total copies. -/
theorem request_eq_requestWith (b : ByteArray) :
    request b = requestWith (exprMsg (exprField (b.size + 1))) exprToValue b := rfl

end Cedarx.Proto
