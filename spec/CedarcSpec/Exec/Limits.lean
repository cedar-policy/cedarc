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
  CedarcSpec.Exec.Limits — the limits on the input of `cedarc --policies`.

  `compilePolicySetEncodedH` (`Exec/Authorizer.lean`) rejects an input whose size
  (`inputSize`: the static policies, the templates and the schema) is above
  `inputSizeMax = 2^30`, and a schema with more than `environmentsMax = 2^20` request
  environments (`environmentCount`). The links are not counted: a relink
  (`Exec/Relink.lean`) keeps the static policies, the templates and the schema, so
  the relinked input has the size of the input.

  The size of an expression (`exprSize`) is 1 per node, the UTF-8 bytes of every
  string literal and attribute name, the bytes of the encoded entity type
  (`Cedarx.Packed.encName`) and of the eid of every uid literal with 8 more, the size
  of every `like` pattern and the bytes of the encoded type of every `is`, 40 per
  call of `ip`, and 1 per element of every list. The size of the schema
  (`schemaSize`) counts the bytes of its names, eids and types and a constant per
  entity type, action, field and list element.
-/
module

public import CedarcSpec.Exec.Template
public import CedarcSpec.Exec.TInput
public import CedarcSpec.Exec.SchemaCheck

namespace Cedarc.Limits

open Cedar.Spec Cedar.Validation Cedar.Data

/-- The largest size of the input of `cedarc --policies` (`inputSize`), `2^30`. -/
public def inputSizeMax : Nat := 1073741824

/-- The largest number of request environments of the schema of an input of
    `cedarc --policies` (`environmentCount`), `2^20`. -/
public def environmentsMax : Nat := 1048576

/-- The size of the entity type `n`: the number of UTF-8 bytes of its encoding
    `Cedarx.Packed.encName n`. -/
public def nameSize (n : Name) : Nat := (Cedarx.Packed.encName n).toUTF8.size

/-- The size of the entity uid `u`: the size of its type, the UTF-8 bytes of its eid, and 8. -/
public def uidSize (u : EntityUID) : Nat := nameSize u.ty + u.eid.toUTF8.size + 8

/-- The size of an element of a `like` pattern: 1 for `*` and 5 for a character. -/
public def patElemSize : PatElem → Nat
  | .star => 1
  | .justChar _ => 5

/-- The size of the `like` pattern `p`: 4, and 1 and `patElemSize` for each element. -/
public def patSize (p : Pattern) : Nat := 4 + (p.map fun e => 1 + patElemSize e).sum

/-- The size of the literal `p`: the UTF-8 bytes of a string, `uidSize` of a uid, and 0 for a
    boolean or an integer. -/
public def primSize : Prim → Nat
  | .bool _ => 0
  | .int _ => 0
  | .string s => s.toUTF8.size
  | .entityUID u => uidSize u

/-- The size of the operator `o`: `patSize` of a `like`, `nameSize` of the type of an `is`, and
    0 for the other operators. -/
public def unaryOpSize : UnaryOp → Nat
  | .like p => patSize p
  | .is ety => nameSize ety
  | _ => 0

/-- The size of the extension function `f`: 40 for `ip`, and 0 for the others. -/
public def extFunSize : ExtFun → Nat
  | .ip => 40
  | _ => 0

mutual
/-- The size of the expression `x`: 1 for each node, `primSize` of each literal, `unaryOpSize`
    and `extFunSize` of each operator, the UTF-8 bytes of each attribute name, and 1 for each
    element of a list (`exprsSize`, `attrsSize`, the attributes of `extHasAttr`). -/
public def exprSize : Expr → Nat
  | .lit p => 1 + primSize p
  | .var _ => 1
  | .ite a b c => 1 + exprSize a + exprSize b + exprSize c
  | .and a b => 1 + exprSize a + exprSize b
  | .or a b => 1 + exprSize a + exprSize b
  | .unaryApp o a => 1 + unaryOpSize o + exprSize a
  | .binaryApp _ a b => 1 + exprSize a + exprSize b
  | .getAttr a s => 1 + exprSize a + s.toUTF8.size
  | .hasAttr a s => 1 + exprSize a + s.toUTF8.size
  | .extHasAttr a s l => 1 + exprSize a + s.toUTF8.size + (l.map fun k => 1 + k.toUTF8.size).sum
  | .set xs => 1 + exprsSize xs
  | .record axs => 1 + attrsSize axs
  | .call f xs => 1 + extFunSize f + exprsSize xs

/-- The sum over the expressions `xs` of 1 and `exprSize`. -/
public def exprsSize : List Expr → Nat
  | [] => 0
  | x :: xs => 1 + exprSize x + exprsSize xs

/-- The sum over the attributes `axs` of 1, the UTF-8 bytes of the attribute name and
    `exprSize` of the expression. -/
public def attrsSize : List (Attr × Expr) → Nat
  | [] => 0
  | (a, x) :: axs => 1 + a.toUTF8.size + exprSize x + attrsSize axs
end

/-- The size of the static policy `p`: the UTF-8 bytes of its id and `exprSize` of its
    expression. -/
public def policySize (p : Policy) : Nat := p.id.toUTF8.size + exprSize p.toExpr

/-- The size of the template `x.2` with the id `x.1`: the UTF-8 bytes of its id, 3, and
    `exprSize` of the expression of the policy with each slot test replaced by `true`
    (`trueified`). -/
public def templateSize (x : TemplateID × Template) : Nat :=
  x.1.toUTF8.size + 3 + exprSize (trueified x.1 x.2).toExpr

/-- The size of the type `t`, counted up to the depth `d`: 0 at the depth 0, 10 and `nameSize`
    for an entity type, 5 and the size of the element for a set, 5 and, for each attribute, 9,
    the UTF-8 bytes of its name and the size of its type for a record, and 1 for the other
    types. -/
public def typeSize : Nat → CedarType → Nat
  | 0, _ => 0
  | _ + 1, .entity ety => 10 + nameSize ety
  | d + 1, .set t => 5 + typeSize d t
  | d + 1, .record rty =>
    5 + (rty.toList.map fun x => 9 + x.1.toUTF8.size + typeSize d x.2.getType).sum
  | _ + 1, .bool _ => 1
  | _ + 1, .int => 1
  | _ + 1, .string => 1
  | _ + 1, .ext _ => 1

/-- The sum over the entity types `ts` of 14 and `nameSize`. -/
public def namesSize (ts : List EntityType) : Nat := (ts.map fun t => 14 + nameSize t).sum

/-- The size of the tag type `t` of an entity type: `typeSize` at the depth `Schema.maxDepth`, and
    0 without a tag type. -/
public def tagsSize : Option CedarType → Nat
  | some t => typeSize Schema.maxDepth t
  | none => 0

/-- The size of the entity type `x.1` of a schema with its entry `x.2`: 17 and `nameSize` of the
    type; for a standard entry, 1, `namesSize` of its ancestors, the size of its attribute record
    type (`typeSize` at the depth `Schema.maxDepth`) and of its tag type (`tagsSize`); for an
    enumerated entry, 5, the sum over its eids of 4 and the UTF-8 bytes of the eid, and 5. -/
public def entrySize : EntityType × EntitySchemaEntry → Nat
  | (ety, .standard e) =>
    17 + nameSize ety + 1 + namesSize e.ancestors.toList +
      typeSize Schema.maxDepth (.record e.attrs) + tagsSize e.tags
  | (ety, .enum es) =>
    17 + nameSize ety + (5 + (es.toList.map fun s => 4 + s.toUTF8.size).sum) + 5

/-- The size of the action `x.1` of a schema with its entry `x.2`: `uidSize` of the action and of
    each ancestor, 20, `namesSize` of its principal types and of its resource types, and the size
    of its context record type (`typeSize` at the depth `Schema.maxDepth`). -/
public def actSize (x : EntityUID × ActionSchemaEntry) : Nat :=
  uidSize x.1 + (x.2.ancestors.toList.map uidSize).sum + 20 +
    namesSize x.2.appliesToPrincipal.toList + namesSize x.2.appliesToResource.toList +
    typeSize Schema.maxDepth (.record x.2.context)

/-- The size of the schema `s`: the sum of `entrySize` over its entity types and of `actSize`
    over its actions. -/
public def schemaSize (s : Schema) : Nat :=
  (s.ets.toList.map entrySize).sum + (s.acts.toList.map actSize).sum

/-- The size of the input `inp` for the schema `s`: the sum of `policySize` over the static
    policies, of `templateSize` over the templates, and `schemaSize s`. The links are not
    counted. -/
public def inputSize (inp : TInput) (s : Schema) : Nat :=
  (inp.statics.map policySize).sum + (inp.templates.map templateSize).sum + schemaSize s

/-- The number of request environments of the schema `s`: the sum over its actions of the
    number of principal types times the number of resource types. It is the length of
    `s.environments` (`Proof.environmentCount_eq`, `Thm/Template/Compile.lean`), computed
    without building the environments. -/
public def environmentCount (s : Schema) : Nat :=
  (s.acts.toList.map fun x =>
    x.2.appliesToPrincipal.toList.length * x.2.appliesToResource.toList.length).sum

/-- Checks that the input `inp` for the schema `s` is within the limits of `cedarc --policies`:
    `inputSize inp s ≤ inputSizeMax` and `environmentCount s ≤ environmentsMax`. -/
public def withinLimits (inp : TInput) (s : Schema) : Bool :=
  decide (inputSize inp s ≤ inputSizeMax) && decide (environmentCount s ≤ environmentsMax)

end Cedarc.Limits
