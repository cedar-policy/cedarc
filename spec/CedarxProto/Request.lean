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
  CedarxProto.Request — the protobuf `Request` message, decoded as cedar-spec's
  `CedarProto` decodes it (`CedarProto/Request.lean`), by total functions.

  The type is `CedarProto`'s `Request`. The message instance and `toRequest` are
  `CedarProto`'s, copied, with two parameters: the `Message Expr` that parses the context
  expressions and the conversion of an expression to a value. `requestWith` takes both;
  `request b` instantiates them with the `Expr` parser of `CedarxProto.Entities`
  (`exprField n`, which replaces the `partial` parser of `CedarProto/Expr.lean`) and this
  package's `exprToValue`, with the bound `b.size + 1` on the nesting of messages, as
  `entities` does. `CedarxProto.Agree` instantiates both with `CedarProto`'s own.
-/
import CedarxProto.Entities
import CedarProto.Request

open Proto

namespace Cedarx.Proto

open Cedar.Spec (Expr Value EntityUID)

/-- `Cedar.Spec.Proto.Request`: the type is `CedarProto`'s own. -/
abbrev Request := Cedar.Spec.Proto.Request

/-- The `Message` instance of `Cedar.Spec.Proto.Request` (`CedarProto/Request.lean`), copied, with
    the expressions of the context parsed by the message `E`. With `Expr`'s own instance it is
    `CedarProto`'s instance (`requestMsgWith_cedarProto` in `CedarxProto.Agree`). -/
@[instance_reducible] def requestMsgWith (E : Message Expr) : Message Request :=
  letI : Message Expr := E
  { parseField := fun (t : Tag) => do
      match t.fieldNum with
      | 1 => parseFieldElement t Cedar.Spec.Proto.Request.principal (update principal)
      | 2 => parseFieldElement t Cedar.Spec.Proto.Request.action (update action)
      | 3 => parseFieldElement t Cedar.Spec.Proto.Request.resource (update resource)
      | 4 =>
        let ctx := Cedar.Spec.Proto.Request.context
        parseFieldElement (β := Proto.Map String Expr) t ctx (update context)
      | _ => let _ ← t.wireType.skip ; pure ignore
    merge := fun x y => {
      principal := Field.merge x.principal y.principal
      action    := Field.merge x.action    y.action
      resource  := Field.merge x.resource  y.resource
      context   := @Field.merge (Proto.Map String Expr) _ x.context y.context
    } }

/-- `requestMsgWith`, with the `Expr` parser `exprField n`: at most `n` levels of nested messages
    in the context. -/
@[instance_reducible] def requestMsg (n : Nat) : Message Request :=
  requestMsgWith (exprMsg (exprField n))

/-- `Cedar.Spec.Proto.Request.toRequest`, with the conversion of the context expressions `V`. -/
def requestOf (V : Expr → Except String Value) : Request → Except String Cedar.Spec.Request
  | { principal, action, resource, context } => do
    .ok {
      principal
      action
      resource
      context := ← do
        let pairs ← context.mapM λ (k, v) => do .ok (k, ← V v)
        .ok $ Cedar.Data.mapOfArray pairs
    }

/-- `Cedar.Spec.Proto.Request.toRequest`, with this package's `exprToValue`. -/
def toRequest : Request → Except String Cedar.Spec.Request := requestOf exprToValue

/-- The request of the protobuf `Request` message `b`, as `CedarProto` decodes it
    (`Message.interpret?`, then `toRequest`), with the message `E` for the context expressions and
    the conversion `V`. -/
def requestWith (E : Message Expr) (V : Expr → Except String Value) (b : ByteArray) :
    Except String Cedar.Spec.Request :=
  letI : Message Request := requestMsgWith E
  (Message.interpret? b : Except String Request) >>= requestOf V

/-- The request of the protobuf `Request` message `b`, as `CedarProto` decodes it, with the bound
    `b.size + 1` on the nesting of messages. -/
def request (b : ByteArray) : Except String Cedar.Spec.Request :=
  requestWith (exprMsg (exprField (b.size + 1))) exprToValue b

end Cedarx.Proto
