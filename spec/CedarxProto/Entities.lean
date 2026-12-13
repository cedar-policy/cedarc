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
  CedarxProto.Entities — the protobuf `Entities` message, decoded as cedar-spec's
  `CedarProto` decodes it, by total functions.

  `CedarProto` (cedar-spec, `cedar-lean/CedarProto`) is the specification. Its
  decoder of entities cannot be reasoned about as it is: the `Expr` parser
  (`Cedar.Spec.Expr.parseField` and the parsers of the expression kinds, one
  `mutual` block of `partial def`s at the end of `CedarProto/Expr.lean`) and
  `Cedar.Spec.Value.exprToValue` (`CedarProto/Value.lean`) are `partial`, so
  they are opaque constants of the logic, and every attribute and tag value
  goes through them.

  This file is that decoder with the two `partial` pieces replaced:

  * `exprField n` is the `mutual` block of `CedarProto/Expr.lean`, copied, with
    a bound `n` on the nesting of messages (`0` fails). The parsers of the
    kinds take the parser of the nested expressions as an argument.
    `entities b` uses the bound `b.size + 1`; a nested message takes at least
    one byte of `b` (its tag), so `CedarProto`'s parser never nests deeper.
  * `exprToValue` and `extExprToValue` are those of `CedarProto/Value.lean`,
    copied, with the recursion made structural (`attach`).
  * `Entity` and `Entities` are the messages of `CedarProto/Entity.lean` and
    `CedarProto/Entities.lean`, copied, with the values parsed by the above.

  Everything else is `CedarProto`'s and `Protobuf`'s own: the `BParsec`
  combinators, `Message` (`parseMessageHelper`, `parseWithLen`), `Proto.Map`,
  `Repeated`, the varint, string and tag parsers, the `Message` instances of
  `Prim`, `EntityUID` and `Name`, the merge functions of the expression kinds,
  `Data.mapOfArray` and `Data.setOfArray`.

  That this file agrees with `CedarProto` is not proved (it cannot be, the
  originals being opaque). It is checked by running both on the protobuf
  encodings of the test fixtures (`cedarx-proto-check`).
-/
import CedarProto.Expr
import CedarProto.EntityUID
import CedarProto.Data
import Protobuf.Map

open Proto

namespace Cedarx.Proto

open Cedar.Spec (Expr Value Prim ExtFun EntityUID EntityData Name)
open Cedar.Spec.Proto (ExprKind)

/-- `Message Expr` with the given field parser, as the `have` at the start of
    each parser of `CedarProto/Expr.lean`'s `mutual` block. -/
@[reducible] def exprMsg (pf : Tag → BParsec (MergeFn Expr)) : Message Expr :=
  { parseField := pf, merge := Expr.merge }

/-! ### The parsers of the expression kinds

Each is the `partial def` of the same name in `CedarProto/Expr.lean`, with the
parser of nested expressions `pf` as an argument. -/

section Kinds

variable (pf : Tag → BParsec (MergeFn Expr))

def ifField (t : Tag) : BParsec (MergeFn ExprKind.If) :=
  letI : Message Expr := exprMsg pf
  do
  match t.fieldNum with
  | 1 =>
    let x : Expr ← Field.guardedParse t
    pureMergeFn (ExprKind.If.mergeTestExpr · x)
  | 2 =>
    let x : Expr ← Field.guardedParse t
    pureMergeFn (ExprKind.If.mergeThenExpr · x)
  | 3 =>
    let x : Expr ← Field.guardedParse t
    pureMergeFn (ExprKind.If.mergeElseExpr · x)
  | _ =>
    t.wireType.skip
    pure ignore

def andField (t : Tag) : BParsec (MergeFn ExprKind.And) :=
  letI : Message Expr := exprMsg pf
  do
  match t.fieldNum with
  | 1 =>
    let x : Expr ← Field.guardedParse t
    pureMergeFn (ExprKind.And.mergeLeft · x)
  | 2 =>
    let x : Expr ← Field.guardedParse t
    pureMergeFn (ExprKind.And.mergeRight · x)
  | _ =>
    t.wireType.skip
    pure ignore

def orField (t : Tag) : BParsec (MergeFn ExprKind.Or) :=
  letI : Message Expr := exprMsg pf
  do
  match t.fieldNum with
  | 1 =>
    let x : Expr ← Field.guardedParse t
    pureMergeFn (ExprKind.Or.mergeLeft · x)
  | 2 =>
    let x : Expr ← Field.guardedParse t
    pureMergeFn (ExprKind.Or.mergeRight · x)
  | _ =>
    t.wireType.skip
    pure ignore

def unaryAppField (t : Tag) : BParsec (MergeFn ExprKind.UnaryApp) :=
  letI : Message Expr := exprMsg pf
  do
  match t.fieldNum with
  | 1 =>
    let x : ExprKind.UnaryApp.Op ← Field.guardedParse t
    pureMergeFn (ExprKind.UnaryApp.mergeOp · x)
  | 2 =>
    let x : Expr ← Field.guardedParse t
    pureMergeFn (ExprKind.UnaryApp.mergeArg · x)
  | _ =>
    t.wireType.skip
    pure ignore

def binaryAppField (t : Tag) : BParsec (MergeFn ExprKind.BinaryApp) :=
  letI : Message Expr := exprMsg pf
  do
  match t.fieldNum with
  | 1 =>
    let x : ExprKind.BinaryApp.Op ← Field.guardedParse t
    pureMergeFn (ExprKind.BinaryApp.mergeOp · x)
  | 2 =>
    let x : Expr ← Field.guardedParse t
    pureMergeFn (ExprKind.BinaryApp.mergeLeft · x)
  | 3 =>
    let x : Expr ← Field.guardedParse t
    pureMergeFn (ExprKind.BinaryApp.mergeRight · x)
  | _ =>
    t.wireType.skip
    pure ignore

def extAppField (t : Tag) : BParsec (MergeFn ExprKind.ExtensionFunctionApp) :=
  letI : Message Expr := exprMsg pf
  do
  match t.fieldNum with
  | 1 =>
    let x : Name ← Field.guardedParse t
    pure (ExprKind.ExtensionFunctionApp.mergeName · x)
  | 2 =>
    let x : Repeated Expr ← Field.guardedParse t
    pureMergeFn (ExprKind.ExtensionFunctionApp.mergeArgs · x)
  | _ =>
    t.wireType.skip
    pure ignore

def getAttrField (t : Tag) : BParsec (MergeFn ExprKind.GetAttr) :=
  letI : Message Expr := exprMsg pf
  do
  match t.fieldNum with
  | 1 =>
    let x : Expr ← Field.guardedParse t
    pureMergeFn (ExprKind.GetAttr.mergeExpr · x)
  | 2 =>
    let x : String ← Field.guardedParse t
    pureMergeFn (ExprKind.GetAttr.mergeAttr · x)
  | _ =>
    t.wireType.skip
    pure ignore

def hasAttrField (t : Tag) : BParsec (MergeFn ExprKind.HasAttr) :=
  letI : Message Expr := exprMsg pf
  do
  match t.fieldNum with
  | 1 =>
    let x : Expr ← Field.guardedParse t
    pureMergeFn (ExprKind.HasAttr.mergeExpr · x)
  | 2 =>
    let x : String ← Field.guardedParse t
    pureMergeFn (ExprKind.HasAttr.mergeAttr · x)
  | _ =>
    t.wireType.skip
    pure ignore

def extHasAttrField (t : Tag) : BParsec (MergeFn ExprKind.ExtHasAttr) :=
  letI : Message Expr := exprMsg pf
  do
  match t.fieldNum with
  | 1 =>
    let x : Expr ← Field.guardedParse t
    pureMergeFn (ExprKind.ExtHasAttr.mergeExpr · x)
  | 2 =>
    let x : Repeated String ← Field.guardedParse t
    pureMergeFn (ExprKind.ExtHasAttr.mergeAttrs · x)
  | _ =>
    t.wireType.skip
    pure ignore

def likeField (t : Tag) : BParsec (MergeFn ExprKind.Like) :=
  letI : Message Expr := exprMsg pf
  do
  match t.fieldNum with
  | 1 =>
    let x : Expr ← Field.guardedParse t
    pureMergeFn (ExprKind.Like.mergeExpr · x)
  | 2 =>
    let x : Repeated Cedar.Spec.PatElem ← Field.guardedParse t
    pureMergeFn (ExprKind.Like.mergePattern · x)
  | _ =>
    t.wireType.skip
    pure ignore

def isField (t : Tag) : BParsec (MergeFn ExprKind.Is) :=
  letI : Message Expr := exprMsg pf
  do
  match t.fieldNum with
  | 1 =>
    let x : Expr ← Field.guardedParse t
    pureMergeFn (ExprKind.Is.mergeExpr · x)
  | 2 =>
    let x : Name ← Field.guardedParse t
    pureMergeFn (ExprKind.Is.mergeEt · x)
  | _ =>
    t.wireType.skip
    pure ignore

def setField (t : Tag) : BParsec (MergeFn ExprKind.Set) :=
  letI : Message Expr := exprMsg pf
  do
  match t.fieldNum with
  | 1 =>
    let x : Repeated Expr ← Field.guardedParse t
    pureMergeFn (ExprKind.Set.mergeElems · x)
  | _ =>
    t.wireType.skip
    pure ignore

def recordField (t : Tag) : BParsec (MergeFn ExprKind.Record) :=
  letI : Message Expr := exprMsg pf
  do
  match t.fieldNum with
  | 1 =>
    let x : Proto.Map String Expr ← Field.guardedParse t
    pureMergeFn (ExprKind.Record.mergeItems · x)
  | _ =>
    t.wireType.skip
    pure ignore

end Kinds

/-- `Cedar.Spec.Expr.parseField`, with at most `n` levels of nested messages
    below this one. -/
def exprField : Nat → Tag → BParsec (MergeFn Expr)
  | 0, _ => throw "expression nests too deep"
  | n + 1, t =>
    let pf := exprField n
    letI : Message ExprKind.If := { parseField := ifField pf, merge := ExprKind.If.merge }
    letI : Message ExprKind.And := { parseField := andField pf, merge := ExprKind.And.merge }
    letI : Message ExprKind.Or := { parseField := orField pf, merge := ExprKind.Or.merge }
    letI : Message ExprKind.UnaryApp :=
      { parseField := unaryAppField pf, merge := ExprKind.UnaryApp.merge }
    letI : Message ExprKind.BinaryApp :=
      { parseField := binaryAppField pf, merge := ExprKind.BinaryApp.merge }
    letI : Message ExprKind.ExtensionFunctionApp :=
      { parseField := extAppField pf, merge := ExprKind.ExtensionFunctionApp.merge }
    letI : Message ExprKind.GetAttr := { parseField := getAttrField pf, merge := ExprKind.GetAttr.merge }
    letI : Message ExprKind.HasAttr := { parseField := hasAttrField pf, merge := ExprKind.HasAttr.merge }
    letI : Message ExprKind.ExtHasAttr :=
      { parseField := extHasAttrField pf, merge := ExprKind.ExtHasAttr.merge }
    letI : Message ExprKind.Like := { parseField := likeField pf, merge := ExprKind.Like.merge }
    letI : Message ExprKind.Is := { parseField := isField pf, merge := ExprKind.Is.merge }
    letI : Message ExprKind.Set := { parseField := setField pf, merge := ExprKind.Set.merge }
    letI : Message ExprKind.Record := { parseField := recordField pf, merge := ExprKind.Record.merge }
    do
    match t.fieldNum with
    | 1 =>
      let x : Prim ← Field.guardedParse t
      pureMergeFn (ExprKind.mergePrim · x)
    | 2 =>
      let x : Cedar.Spec.Var ← Field.guardedParse t
      pureMergeFn (ExprKind.mergeVar · x)
    | 4 =>
      let x : ExprKind.If ← Field.guardedParse t
      pureMergeFn (ExprKind.mergeIf · x)
    | 5 =>
      let x : ExprKind.And ← Field.guardedParse t
      pureMergeFn (ExprKind.mergeAnd · x)
    | 6 =>
      let x : ExprKind.Or ← Field.guardedParse t
      pureMergeFn (ExprKind.mergeOr · x)
    | 7 =>
      let x : ExprKind.UnaryApp ← Field.guardedParse t
      pureMergeFn (ExprKind.mergeUApp · x)
    | 8 =>
      let x : ExprKind.BinaryApp ← Field.guardedParse t
      pureMergeFn (ExprKind.mergeBApp · x)
    | 9 =>
      let x : ExprKind.ExtensionFunctionApp ← Field.guardedParse t
      pureMergeFn (ExprKind.mergeExtApp · x)
    | 10 =>
      let x : ExprKind.GetAttr ← Field.guardedParse t
      pureMergeFn (ExprKind.mergeGetAttr · x)
    | 11 =>
      let x : ExprKind.HasAttr ← Field.guardedParse t
      pureMergeFn (ExprKind.mergeHasAttr · x)
    | 12 =>
      let x : ExprKind.Like ← Field.guardedParse t
      pureMergeFn (ExprKind.mergeLike · x)
    | 13 =>
      let x : ExprKind.Is ← Field.guardedParse t
      pureMergeFn (ExprKind.mergeIs · x)
    | 14 =>
      let x : ExprKind.Set ← Field.guardedParse t
      pureMergeFn (ExprKind.mergeSet · x)
    | 15 =>
      let x : ExprKind.Record ← Field.guardedParse t
      pureMergeFn (ExprKind.mergeRecord · x)
    | 16 =>
      let x : ExprKind.ExtHasAttr ← Field.guardedParse t
      pureMergeFn (ExprKind.mergeExtHasAttr · x)
    | _ =>
      t.wireType.skip
      pure ignore

/-! ### Values (`CedarProto/Value.lean`) -/

/-- `Cedar.Spec.Value.merge`. -/
@[inline]
def mergeValue (v1 : Value) (v2 : Value) : Value :=
  match v1, v2 with
  | .prim (.bool b1), .prim (.bool b2) => .prim (.bool (Field.merge b1 b2))
  | .prim (.int _), .prim (.int i2) => .prim (.int i2)
  | .prim (.string s1), .prim (.string s2) => .prim (.string (Field.merge s1 s2))
  | .prim (.entityUID _), .prim (.entityUID e2) => .prim (.entityUID e2)
  | .set s1, .set s2 => Cedar.Data.Set.make (s1.elts ++ s2.elts)
  | .record m1, .record m2 => Cedar.Data.Map.make (m1.toList ++ m2.toList)
  | .ext _, .ext _ => panic!("merge for Value.ext is not yet implemented")
  | _, _ => v2

/-- `extExprToValue` of `CedarProto/Value.lean`. -/
def extExprToValue (xfn : ExtFun) (args : List Expr) : Except String Value :=
  match xfn, args with
  | .decimal, [.lit (.string s)] => match Cedar.Spec.Ext.Decimal.decimal s with
    | .some v => .ok $ .ext (.decimal v)
    | .none => .error s!"exprToValue: failed to parse decimal {s}"
  | .ip, [.lit (.string s)] => match Cedar.Spec.Ext.IPAddr.ip s with
    | .some v => .ok $ .ext (.ipaddr v)
    | .none => .error s!"exprToValue: failed to parse ip {s}"
  | .datetime, [.lit (.string s)] => match Cedar.Spec.Ext.Datetime.parse s with
    | .some v => .ok $ .ext (.datetime v)
    | .none => .error s!"exprToValue: failed to parse datetime {s}"
  | .duration, [.lit (.string s)] => match Cedar.Spec.Ext.Datetime.Duration.parse s with
    | .some v => .ok $ .ext (.duration v)
    | .none => .error s!"exprToValue: failed to parse duration {s}"
  | .offset, [.call xfn₁ args₁, .call xfn₂ args₂] => do
    let arg₁ ← extExprToValue xfn₁ args₁
    let arg₂ ← extExprToValue xfn₂ args₂
    match arg₁, arg₂ with
    | .ext (.datetime dt), .ext (.duration dr) => .ok ∘ .ext ∘ .datetime $ dt.val + dr.val
    | _, _ => .error s!"exprToValue: unexpected argument to datetime offset\n{repr (Expr.call xfn args)}"
  | _, _ => .error s!"exprToValue: unexpected extension value\n{repr (Expr.call xfn args)}"

/-- `Cedar.Spec.Value.exprToValue`. -/
def exprToValue : Expr → Except String Value
  | .lit p => .ok (.prim p)
  | .record r => do
      let attrs ← r.attach.mapM λ ⟨⟨attr, e⟩, _⟩ => do .ok ⟨attr, ← exprToValue e⟩
      .ok $ .record (Cedar.Data.mapOfArray attrs.toArray)
  | .set s => do
      let elts ← s.attach.mapM λ ⟨e, _⟩ => exprToValue e
      .ok $ .set (Cedar.Data.setOfArray elts.toArray)
  | .call xfn args => extExprToValue xfn args
  | e => .error s!"exprToValue: invalid input expression {repr e}"
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  · have := List.sizeOf_lt_of_mem ‹_ ∈ r›
    simp only [Prod.mk.sizeOf_spec] at this
    omega
  · have := List.sizeOf_lt_of_mem ‹_ ∈ s›
    omega

/-- `Field Value` of `CedarProto/Value.lean`, with at most `n` levels of nested
    messages in the expression. -/
@[instance_reducible] def valueField (n : Nat) : Field Value :=
  letI : Message Expr := exprMsg (exprField n)
  Field.fromInterFieldFallible exprToValue mergeValue

/-! ### Entities (`CedarProto/Entity.lean`, `CedarProto/Entities.lean`) -/

/-- `Cedar.Spec.Proto.Entity`, with the attributes and tags as arrays. -/
structure Entity where
  uid : EntityUID
  attrs : Array (String × Value)
  ancestors : Array EntityUID
  tags : Array (String × Value)
deriving Inhabited

/-- The `Message` instance of `Cedar.Spec.Proto.Entity`. -/
@[instance_reducible] def entityMsg (n : Nat) : Message Entity :=
  letI : Field Value := valueField n
  { parseField := fun (t : Tag) => do
      match t.fieldNum with
      | 1 => parseFieldElement t Entity.uid (update uid)
      | 2 => parseFieldElement (β := Proto.Map String Value) t Entity.attrs (update attrs)
      | 3 => parseFieldElement (β := Repeated EntityUID) t Entity.ancestors (update ancestors)
      | 4 => parseFieldElement (β := Proto.Map String Value) t Entity.tags (update tags)
      | _ => let _ ← t.wireType.skip ; pure ignore
    merge := fun x y => {
      uid       := Field.merge x.uid       y.uid
      attrs     := @Field.merge (Proto.Map String Value) _ x.attrs y.attrs
      ancestors := @Field.merge (Repeated EntityUID) _ x.ancestors y.ancestors
      tags      := @Field.merge (Proto.Map String Value) _ x.tags y.tags
    } }

/-- `Cedar.Spec.Proto.Entities`. -/
structure Entities where
  entities : Array Entity
deriving Inhabited

/-- The `Message` instance of `Cedar.Spec.Proto.Entities`. -/
@[instance_reducible] def entitiesMsg (n : Nat) : Message Entities :=
  letI : Message Entity := entityMsg n
  { parseField := fun (t : Tag) => do
      match t.fieldNum with
      | 1 => parseFieldElement (β := Repeated Entity) t Entities.entities (update entities)
      | _ => let _ ← t.wireType.skip ; pure ignore
    merge := fun x y => { entities := x.entities ++ y.entities } }

/-- `Cedar.Spec.Proto.Entities.toEntities`. -/
def Entities.toEntities (e : Entities) : Cedar.Spec.Entities :=
  Cedar.Data.mapOfArray $ e.entities.map λ { uid, attrs, ancestors, tags } => (
    uid,
    {
      attrs := Cedar.Data.mapOfArray attrs
      ancestors := Cedar.Data.setOfArray ancestors
      tags := Cedar.Data.mapOfArray tags
    }
  )

/-- The entities of the protobuf `Entities` message `b`, as `CedarProto` decodes
    them (`Message.interpret?`, then `toEntities`). -/
def entities (b : ByteArray) : Except String Cedar.Spec.Entities :=
  letI : Message Entities := entitiesMsg (b.size + 1)
  (Message.interpret? b : Except String Entities).map Entities.toEntities

end Cedarx.Proto
