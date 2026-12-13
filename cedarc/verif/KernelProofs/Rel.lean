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

import KernelProofs.Basic
import CedarcSpec.Exec.MergedTyping
import CedarcSpec.Exec.TInput

/-!
# The relations between the translated Rust types and the Lean ones

A string is related to its UTF-8 bytes (`RStr`). Records, entity schemas, action schemas,
sets and capability lists are related element by element, in list order: `Cedar.Data.Map` and
`Cedar.Data.Set` keep their entries in a list (`kvs`, `elts`), and `find?` reads that list front
to back, as the Rust loops do. The relations are defined by recursion on the Rust value.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Validation Cedar.Data

namespace KernelProofs

def RName (n : cedarc_kernel.types.Name) (n' : Name) : Prop :=
  RStr n.id n'.id ∧ List.Forall₂ RStr n.path.val n'.path

def RUid (u : cedarc_kernel.types.Uid) (u' : EntityUID) : Prop :=
  RName u.ty u'.ty ∧ RStr u.eid u'.eid

def RPrim : cedarc_kernel.types.Prim → Prim → Prop
  | .Bool b, .bool b' => b = b'
  | .Int i, .int j => i.bv = j.toBitVec
  | .Str s, .string t => RStr s t
  | .Uid u, .entityUID u' => RUid u u'
  | _, _ => False

def absVar : cedarc_kernel.types.Var → Var
  | .Principal => .principal
  | .Action => .action
  | .Resource => .resource
  | .Context => .context

/-- A pattern character is its code point. -/
def RPatElem : cedarc_kernel.types.PatElem → PatElem → Prop
  | .Star, .star => True
  | .JustChar c, .justChar c' => c.bv = c'.val.toBitVec
  | _, _ => False

def RPattern (p : alloc.vec.Vec cedarc_kernel.types.PatElem) (p' : Pattern) : Prop :=
  List.Forall₂ RPatElem p.val p'

def RUnaryOp : cedarc_kernel.types.UnaryOp → UnaryOp → Prop
  | .Not, .not => True
  | .Neg, .neg => True
  | .IsEmpty, .isEmpty => True
  | .Like p, .like p' => RPattern p p'
  | .Is n, .is n' => RName n n'
  | _, _ => False

def absBinOp : cedarc_kernel.types.BinaryOp → BinaryOp
  | .Eq => .eq
  | .Mem => .mem
  | .HasTag => .hasTag
  | .GetTag => .getTag
  | .Less => .less
  | .LessEq => .lessEq
  | .Add => .add
  | .Sub => .sub
  | .Mul => .mul
  | .Contains => .contains
  | .ContainsAll => .containsAll
  | .ContainsAny => .containsAny

def absExtFun : cedarc_kernel.types.ExtFun → ExtFun
  | .Decimal => .decimal
  | .LessThan => .lessThan
  | .LessThanOrEqual => .lessThanOrEqual
  | .GreaterThan => .greaterThan
  | .GreaterThanOrEqual => .greaterThanOrEqual
  | .Ip => .ip
  | .IsIpv4 => .isIpv4
  | .IsIpv6 => .isIpv6
  | .IsLoopback => .isLoopback
  | .IsMulticast => .isMulticast
  | .IsInRange => .isInRange
  | .Datetime => .datetime
  | .Duration => .duration
  | .Offset => .offset
  | .DurationSince => .durationSince
  | .ToDate => .toDate
  | .ToTime => .toTime
  | .ToMilliseconds => .toMilliseconds
  | .ToSeconds => .toSeconds
  | .ToMinutes => .toMinutes
  | .ToHours => .toHours
  | .ToDays => .toDays

mutual
def RExpr : cedarc_kernel.types.Expr → Expr → Prop
  | .Lit p, .lit p' => RPrim p p'
  | .Var v, .var v' => absVar v = v'
  | .Ite a b c, .ite a' b' c' => RExpr a a' ∧ RExpr b b' ∧ RExpr c c'
  | .And a b, .and a' b' => RExpr a a' ∧ RExpr b b'
  | .Or a b, .or a' b' => RExpr a a' ∧ RExpr b b'
  | .UnaryApp o a, .unaryApp o' a' => RUnaryOp o o' ∧ RExpr a a'
  | .BinaryApp o a b, .binaryApp o' a' b' => absBinOp o = o' ∧ RExpr a a' ∧ RExpr b b'
  | .GetAttr a s, .getAttr a' s' => RExpr a a' ∧ RStr s s'
  | .HasAttr a s, .hasAttr a' s' => RExpr a a' ∧ RStr s s'
  | .ExtHasAttr a s l, .extHasAttr a' s' l' => RExpr a a' ∧ RStr s s' ∧ List.Forall₂ RStr l.val l'
  | .Set xs, .set xs' => RExprs xs.val xs'
  | .Record axs, .record axs' => RAttrExprs axs.val axs'
  | .Call f xs, .call f' xs' => absExtFun f = f' ∧ RExprs xs.val xs'
  | _, _ => False

def RExprs : List cedarc_kernel.types.Expr → List Expr → Prop
  | [], [] => True
  | x :: xs, x' :: xs' => RExpr x x' ∧ RExprs xs xs'
  | _, _ => False

def RAttrExprs : List (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Expr) → List (Attr × Expr) → Prop
  | [], [] => True
  | (a, x) :: axs, (a', x') :: axs' => RStr a a' ∧ RExpr x x' ∧ RAttrExprs axs axs'
  | _, _ => False
end

/-- The constructors the walk types so far: `lit`, `var`, `ite`, `and`, `getAttr`. -/
def Frag : Expr → Prop
  | .lit _ | .var _ => True
  | .ite a b c => Frag a ∧ Frag b ∧ Frag c
  | .and a b => Frag a ∧ Frag b
  | .getAttr a _ => Frag a
  | _ => False

def absBT : cedarc_kernel.types.BoolType → BoolType
  | .AnyBool => .anyBool
  | .TT => .tt
  | .FF => .ff

def absExt : cedarc_kernel.types.ExtType → ExtType
  | .IpAddr => .ipAddr
  | .Decimal => .decimal
  | .Datetime => .datetime
  | .Duration => .duration

mutual
def RTy : cedarc_kernel.types.CedarType → CedarType → Prop
  | .Bool b, .bool b' => absBT b = b'
  | .Int, .int => True
  | .Str, .string => True
  | .Entity n, .entity n' => RName n n'
  | .Set t, .set t' => RTy t t'
  | .Record fs, .record m => RFields fs.val m.toList
  | .Ext e, .ext e' => absExt e = e'
  | _, _ => False

def RFields : List cedarc_kernel.types.Field → List (Attr × QualifiedType) → Prop
  | [], [] => True
  | .mk a r t :: fs, (a', q) :: kvs => RStr a a' ∧ RQual r t q ∧ RFields fs kvs
  | _, _ => False

def RQual : Bool → cedarc_kernel.types.CedarType → QualifiedType → Prop
  | true, t, .required t' => RTy t t'
  | false, t, .optional t' => RTy t t'
  | _, _, _ => False
end

def ROptTy : Option cedarc_kernel.types.CedarType → Option CedarType → Prop
  | none, none => True
  | some t, some t' => RTy t t'
  | _, _ => False

def RStdEntry (e : cedarc_kernel.types.StdEntry) (e' : StandardSchemaEntry) : Prop :=
  List.Forall₂ RName e.ancestors.val e'.ancestors.elts ∧ RFields e.attrs.val e'.attrs.toList ∧
  ROptTy e.tags e'.tags

def REntry : cedarc_kernel.types.Entry → EntitySchemaEntry → Prop
  | .Standard e, .standard e' => RStdEntry e e'
  | .Enum es, .enum eids => List.Forall₂ RStr es.val eids.elts
  | _, _ => False

def REts (ets : alloc.vec.Vec cedarc_kernel.types.EtsEntry) (ets' : EntitySchema) : Prop :=
  List.Forall₂ (fun (e : cedarc_kernel.types.EtsEntry) (p : EntityType × EntitySchemaEntry) =>
    RName e.ty p.1 ∧ REntry e.entry p.2) ets.val ets'.toList

def RActEntry (e : cedarc_kernel.types.ActEntry) (e' : ActionSchemaEntry) : Prop :=
  List.Forall₂ RName e.applies_to_principal.val e'.appliesToPrincipal.elts ∧
  List.Forall₂ RName e.applies_to_resource.val e'.appliesToResource.elts ∧
  List.Forall₂ RUid e.ancestors.val e'.ancestors.elts ∧
  RFields e.context.val e'.context.toList

def RActs (acts : alloc.vec.Vec cedarc_kernel.types.ActsEntry) (acts' : ActionSchema) : Prop :=
  List.Forall₂ (fun (e : cedarc_kernel.types.ActsEntry) (p : EntityUID × ActionSchemaEntry) =>
    RUid e.uid p.1 ∧ RActEntry e.entry p.2) acts.val acts'.toList

def RSchema (s : cedarc_kernel.types.Schema) (s' : Schema) : Prop :=
  REts s.ets s'.ets ∧ RActs s.acts s'.acts

def RReqTy (r : cedarc_kernel.types.RequestType) (r' : RequestType) : Prop :=
  RName r.principal r'.principal ∧
  RUid r.action r'.action ∧
  RName r.resource r'.resource ∧
  RFields r.context.val r'.context.toList

def REnv (e : cedarc_kernel.types.Env) (env : TypeEnv) : Prop :=
  REts e.ets env.ets ∧ RActs e.acts env.acts ∧ RReqTy e.reqty env.reqty

def RScope : cedarc_kernel.types.Scope → Scope → Prop
  | .Any, .any => True
  | .Eq u, .eq u' => RUid u u'
  | .Mem u, .mem u' => RUid u u'
  | .Is n, .is n' => RName n n'
  | .IsMem n u, .isMem n' u' => RName n n' ∧ RUid u u'
  | _, _ => False

def RActionScope : cedarc_kernel.types.ActionScope → ActionScope → Prop
  | .ActionScope s, .actionScope s' => RScope s s'
  | .ActionInAny us, .actionInAny us' => List.Forall₂ RUid us.val us'
  | _, _ => False

def absEffect : cedarc_kernel.types.Effect → Effect
  | .Permit => .permit
  | .Forbid => .forbid

def absKind : cedarc_kernel.types.ConditionKind → ConditionKind
  | .When => .when
  | .Unless => .unless

def RCondition (c : cedarc_kernel.types.Condition) (c' : Condition) : Prop :=
  absKind c.kind = c'.kind ∧ RExpr c.body c'.body

def RPolicy (p : cedarc_kernel.types.Policy) (p' : Policy) : Prop :=
  RStr p.id p'.id ∧ absEffect p.effect = p'.effect ∧
  RScope p.principal_scope p'.principalScope.scope ∧
  RActionScope p.action_scope p'.actionScope ∧
  RScope p.resource_scope p'.resourceScope.scope ∧
  List.Forall₂ RCondition p.condition.val p'.condition

def RUidOrSlot : cedarc_kernel.tinput.UidOrSlot → EntityUIDOrSlot → Prop
  | .EntityUid u, .entityUID u' => RUid u u'
  | .Slot s, .slot s' => RStr s s'
  | _, _ => False

def RScopeTemplate : cedarc_kernel.tinput.ScopeTemplate → ScopeTemplate → Prop
  | .Any, .any => True
  | .Eq e, .eq e' => RUidOrSlot e e'
  | .Mem e, .mem e' => RUidOrSlot e e'
  | .Is n, .is n' => RName n n'
  | .IsMem n e, .isMem n' e' => RName n n' ∧ RUidOrSlot e e'
  | _, _ => False

/-- The scope inside a `PrincipalScopeTemplate`. -/
def ptScope : PrincipalScopeTemplate → ScopeTemplate
  | .principalScope s => s

/-- The scope inside a `ResourceScopeTemplate`. -/
def rtScope : ResourceScopeTemplate → ScopeTemplate
  | .resourceScope s => s

def RTemplate (t : cedarc_kernel.tinput.Template) (t' : Template) : Prop :=
  absEffect t.effect = t'.effect ∧
  RScopeTemplate t.principal_scope (ptScope t'.principalScope) ∧
  RActionScope t.action_scope t'.actionScope ∧
  RScopeTemplate t.resource_scope (rtScope t'.resourceScope) ∧
  List.Forall₂ RCondition t.condition.val t'.condition

/-- A slot environment is related binding by binding, in the order of its `Map` list. -/
def RSlotEnv (e : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Uid)) (σ : SlotEnv) :
    Prop :=
  List.Forall₂ (fun (b : alloc.vec.Vec Std.U8 × cedarc_kernel.types.Uid) (b' : SlotID × EntityUID) =>
    RStr b.1 b'.1 ∧ RUid b.2 b'.2) e.val σ.toList

def RLink (l : cedarc_kernel.tinput.TemplateLinkedPolicy) (l' : TemplateLinkedPolicy) : Prop :=
  RStr l.id l'.id ∧ RStr l.template_id l'.templateId ∧ RSlotEnv l.slot_env l'.slotEnv

def RTemplates (ts : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.tinput.Template))
    (ts' : List (TemplateID × Template)) : Prop :=
  List.Forall₂ (fun (p : alloc.vec.Vec Std.U8 × cedarc_kernel.tinput.Template)
    (q : TemplateID × Template) => RStr p.1 q.1 ∧ RTemplate p.2 q.2) ts.val ts'

def RTInput (i : cedarc_kernel.tinput.TInput) (i' : Cedarc.TInput) : Prop :=
  List.Forall₂ RPolicy i.statics.val i'.statics ∧ RTemplates i.templates i'.templates ∧
  List.Forall₂ RLink i.links.val i'.links

def RKey : cedarc_kernel.types.Key → Key → Prop
  | .Attr a, .attr a' => RStr a a'
  | .Tag x, .tag x' => RExpr x x'
  | _, _ => False

def RCap (c : cedarc_kernel.types.Cap) (p : Expr × Key) : Prop := RExpr c.e p.1 ∧ RKey c.k p.2

def RCaps (cs : alloc.vec.Vec cedarc_kernel.types.Cap) (c : Capabilities) : Prop :=
  List.Forall₂ RCap cs.val c

def RRead (r : cedarc_kernel.types.Read) (p : Expr × Attr) : Prop := RExpr r.e p.1 ∧ RStr r.a p.2

def RReads (rs : alloc.vec.Vec cedarc_kernel.types.Read) (l : List (Expr × Attr)) : Prop :=
  List.Forall₂ RRead rs.val l

def ROptReads : Option (alloc.vec.Vec cedarc_kernel.types.Read) → Option (List (Expr × Attr)) → Prop
  | none, none => True
  | some rs, some l => RReads rs l
  | _, _ => False

def RSlim (s : cedarc_kernel.types.Slim) (s' : Cedarc.Merged.Slim) : Prop :=
  RTy s.ty s'.ty ∧ s.safe = s'.safe ∧ ROptReads s.reads s'.reads ∧ RReads s.guards s'.guards

/-- A node's result in one environment. A typed result is related through its slim annotation,
    the expression of its typed expression and its capabilities. -/
def ROut : cedarc_kernel.types.Out → Option ResultType → Prop
  | .Dead, none => True
  | .Error, some (.error _) => True
  | .Typed s e cs, some (.ok (tx, c)) => RSlim s (Cedarc.Merged.slimT tx) ∧ RExpr e tx.toExpr ∧ RCaps cs c
  | _, _ => False

def RAnn : cedarc_kernel.types.Ann → Cedarc.Merged.Ann → Prop
  | .Dead, none => True
  | .Error, some (.error ()) => True
  | .Typed s, some (.ok s') => RSlim s s'
  | _, _ => False

def RIn : cedarc_kernel.types.In → Option (Expr × Capabilities) → Prop
  | .Dead, none => True
  | .Live y cs, some (y', c) => RExpr y y' ∧ RCaps cs c
  | _, _ => False

def RAnns (a : alloc.vec.Vec cedarc_kernel.types.Ann) (a' : List Cedarc.Merged.Ann) : Prop :=
  List.Forall₂ RAnn a.val a'

mutual
def RMExpr : cedarc_kernel.types.MTypedExpr → Cedarc.Merged.MTypedExpr → Prop
  | .Lit p a, .lit p' a' => RPrim p p' ∧ RAnns a a'
  | .Var v a, .var v' a' => absVar v = v' ∧ RAnns a a'
  | .Ite x y z a, .ite x' y' z' a' => RMExpr x x' ∧ RMExpr y y' ∧ RMExpr z z' ∧ RAnns a a'
  | .And x y a, .and x' y' a' => RMExpr x x' ∧ RMExpr y y' ∧ RAnns a a'
  | .Or x y a, .or x' y' a' => RMExpr x x' ∧ RMExpr y y' ∧ RAnns a a'
  | .UnaryApp o x a, .unaryApp o' x' a' => RUnaryOp o o' ∧ RMExpr x x' ∧ RAnns a a'
  | .BinaryApp o x y a, .binaryApp o' x' y' a' =>
    absBinOp o = o' ∧ RMExpr x x' ∧ RMExpr y y' ∧ RAnns a a'
  | .GetAttr x s a, .getAttr x' s' a' => RMExpr x x' ∧ RStr s s' ∧ RAnns a a'
  | .HasAttr x s a, .hasAttr x' s' a' => RMExpr x x' ∧ RStr s s' ∧ RAnns a a'
  | .ExtHasAttr x s l a, .extHasAttr x' s' l' a' =>
    RMExpr x x' ∧ RStr s s' ∧ List.Forall₂ RStr l.val l' ∧ RAnns a a'
  | .Set xs a, .set xs' a' => RMExprs xs.val xs' ∧ RAnns a a'
  | .Record axs a, .record axs' a' => RAttrMExprs axs.val axs' ∧ RAnns a a'
  | .Call f xs a, .call f' xs' a' => absExtFun f = f' ∧ RMExprs xs.val xs' ∧ RAnns a a'
  | _, _ => False

def RMExprs : List cedarc_kernel.types.MTypedExpr → List Cedarc.Merged.MTypedExpr → Prop
  | [], [] => True
  | x :: xs, x' :: xs' => RMExpr x x' ∧ RMExprs xs xs'
  | _, _ => False

def RAttrMExprs :
    List (alloc.vec.Vec Std.U8 × cedarc_kernel.types.MTypedExpr) → List (Attr × Cedarc.Merged.MTypedExpr) → Prop
  | [], [] => True
  | (a, x) :: axs, (a', x') :: axs' => RStr a a' ∧ RMExpr x x' ∧ RAttrMExprs axs axs'
  | _, _ => False
end

end KernelProofs
