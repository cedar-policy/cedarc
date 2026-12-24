/*
 * Copyright Cedar Contributors
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *      https://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

//! Conversion of cedar-policy-core's schema and policies to the kernel's types. The results are
//! the values the Lean `cedarc` gets from cedar-spec's protobuf decoding
//! (`CedarProto/Schema.lean`, `Type.lean`, `Expr.lean`, `TemplateBody.lean`) of what
//! cedar-policy encodes
//! (`cedar-policy-4.16.0/src/proto/{validator,policy,ast}.rs`):
//!
//! - entity types and actions sorted by `Name.lt` and `EntityUID.lt`
//!   (`Cedar/Spec/Value.lean:226,235`: the `id` first, then the `path`), duplicates dropped
//!   (`Data.mapOfArray`, `CedarProto/Data.lean`);
//! - ancestors computed from the descendants of every declaration
//!   (`descendantsToAncestors`), as sorted sets; `appliesTo` sets and enum choices sorted,
//!   duplicates dropped (`Data.setOfArray`);
//! - record types sorted by attribute (`Data.mapOfArray`); the attributes come from a
//!   `BTreeMap<SmolStr, _>`, whose order is the byte order of UTF-8, which is the order of
//!   Lean's `String` (`docs/CEDARC_RUST.md` §4);
//! - a record literal keeps the order of cedar-policy-core's `BTreeMap` (the order the encoder
//!   writes; Lean does not sort it at decoding);
//! - an extension function or type is selected by its base name (Lean's `mergeName` and
//!   `toCedarType` read `n.id`);
//! - a template's condition is `[when e]` for the non-scope constraints `e`, or `[]` without
//!   them (`Conditions.fromExpr`); a slot is named after its scope (`withSlot`);
//! - the templates and links are in the order of cedar-policy-core's `PolicySet`, which is
//!   the order its encoder writes them in (`From<&ast::PolicySet> for models::PolicySet`).

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use cedar_policy_core::ast;
use cedar_policy_core::validator::types as vt;
use cedar_policy_core::validator::{ValidatorEntityTypeKind, ValidatorSchema};
use cedarc_kernel::tinput::{ScopeTemplate, Template, TemplateLinkedPolicy, UidOrSlot};
use cedarc_kernel::types::*;

/// The error of a conversion to the kernel's types, as a message: the input contains something
/// that the Lean `cedarc` rejects when it decodes its protobuf input, or that cedar-policy's
/// protobuf encoder cannot encode.
pub type ConvErr = String;

fn bytes(s: &str) -> Vec<u8> {
    s.as_bytes().to_vec()
}

/// Converts a cedar-policy name to the kernel's `Name`.
pub fn internal_name(n: &ast::InternalName) -> Name {
    Name {
        id: Rc::new(bytes(n.basename().as_ref())),
        path: Rc::new(
            n.namespace_components()
                .map(|c| bytes(c.as_ref()))
                .collect(),
        ),
    }
}

/// Converts an entity type name to the kernel's `Name`.
pub fn entity_type(t: &ast::EntityType) -> Name {
    internal_name(t.name().as_ref())
}

/// Converts an entity UID to the kernel's `Uid`.
pub fn uid(u: &ast::EntityUID) -> Uid {
    Uid {
        ty: entity_type(u.entity_type()),
        eid: Rc::new(bytes(u.eid().as_ref())),
    }
}

/// The key of `Name.lt`: `id` first, then `path`, each compared as byte strings.
fn name_key(n: &Name) -> (&[u8], &[Vec<u8>]) {
    (&n.id, &n.path)
}

fn name_cmp(a: &Name, b: &Name) -> Ordering {
    name_key(a).cmp(&name_key(b))
}

fn uid_cmp(a: &Uid, b: &Uid) -> Ordering {
    name_cmp(&a.ty, &b.ty).then_with(|| a.eid.cmp(&b.eid))
}

/// `Data.setOfArray` on names: sorted by `Name.lt`, duplicates dropped.
fn name_set(mut ns: Vec<Name>) -> Vec<Name> {
    ns.sort_by(name_cmp);
    ns.dedup_by(|a, b| name_cmp(a, b) == Ordering::Equal);
    ns
}

fn uid_set(mut us: Vec<Uid>) -> Vec<Uid> {
    us.sort_by(uid_cmp);
    us.dedup_by(|a, b| uid_cmp(a, b) == Ordering::Equal);
    us
}

/// Converts the validator type `t` to the kernel's `CedarType`. It fails where cedar-policy's
/// protobuf encoder (`From<&types::Type> for models::Type`) panics.
///
/// The result is the type the Lean `cedarc` decodes from cedar-policy's encoding of `t`
/// (`ProtoType.toCedarType`).
pub fn cedar_type(t: &vt::Type) -> Result<CedarType, ConvErr> {
    Ok(match t {
        vt::Type::Bool(vt::BoolType::AnyBool) => CedarType::Bool(BoolType::AnyBool),
        vt::Type::Long => CedarType::Int,
        vt::Type::String => CedarType::Str,
        vt::Type::Set {
            element_type: Some(el),
        } => CedarType::Set(Box::new(cedar_type(el)?)),
        vt::Type::Entity(vt::EntityKind::Entity(lub)) => match lub.get_single_entity() {
            Some(e) => CedarType::Entity(entity_type(e)),
            None => return Err(format!("schema type {t} is not a single entity type")),
        },
        vt::Type::Record {
            attrs,
            open_attributes: vt::OpenTag::ClosedAttributes,
        } => CedarType::Record(std::rc::Rc::new(fields(attrs)?)),
        vt::Type::ExtensionType { name } => {
            CedarType::Ext(match name.as_ref().basename().as_ref() {
                "ipaddr" => ExtType::IpAddr,
                "decimal" => ExtType::Decimal,
                "datetime" => ExtType::Datetime,
                "duration" => ExtType::Duration,
                _ => return Err(format!("unknown extension type name: {name}")),
            })
        }
        _ => return Err(format!("schema type {t} cannot be encoded")),
    })
}

/// Converts the attributes of a record type to the kernel's fields, in the order of the
/// attributes' `BTreeMap`.
pub fn fields(attrs: &vt::Attributes) -> Result<Vec<Field>, ConvErr> {
    let mut out = Vec::new();
    for (k, a) in attrs.iter() {
        out.push(Field {
            attr: bytes(k),
            required: a.is_required,
            ty: cedar_type(&a.attr_type)?,
        });
    }
    Ok(out)
}

const EXTERNAL: &str = "schema declares entity types or actions `external` (RFC 116), but a complete schema is required here";

/// The id and the path of an entity type name.
type NameKey = (Vec<u8>, Vec<Vec<u8>>);

/// Converts the validator schema `s` to the kernel's `Schema`.
///
/// The result is the schema the Lean `cedarc` decodes from cedar-policy's protobuf encoding of
/// `s` (`Proto.Schema.toSchema`).
pub fn schema(s: &ValidatorSchema) -> Result<Schema, ConvErr> {
    // `descendantsToAncestors` on the entity types: the ancestors of `d` are the types that
    // list `d` as a descendant. Keyed by `name_key`; a later declaration of a name replaces
    // an earlier one (`insertMany`).
    let mut desc: BTreeMap<NameKey, Vec<Name>> = BTreeMap::new();
    for e in s.entity_types() {
        let n = entity_type(e.name());
        desc.insert(
            (n.id.to_vec(), n.path.to_vec()),
            e.descendants.iter().map(entity_type).collect(),
        );
    }
    let mut anc: BTreeMap<NameKey, Vec<Name>> = BTreeMap::new();
    for ((id, path), ds) in &desc {
        for d in ds {
            anc.entry((d.id.to_vec(), d.path.to_vec()))
                .or_default()
                .push(Name {
                    id: Rc::new(id.clone()),
                    path: Rc::new(path.clone()),
                });
        }
    }
    let mut ets = Vec::new();
    for e in s.entity_types() {
        let ty = entity_type(e.name());
        let ancestors = name_set(
            anc.remove(&(ty.id.to_vec(), ty.path.to_vec()))
                .unwrap_or_default(),
        );
        let entry = match &e.kind {
            ValidatorEntityTypeKind::External => return Err(EXTERNAL.to_string()),
            ValidatorEntityTypeKind::Standard(_) => Entry::Standard(StdEntry {
                ancestors,
                attrs: fields(e.attributes())?,
                tags: match e.tag_type() {
                    Some(t) => Some(cedar_type(t)?),
                    None => None,
                },
            }),
            ValidatorEntityTypeKind::Enum(choices) => {
                let set: BTreeSet<Vec<u8>> = choices.iter().map(|c| bytes(c.as_ref())).collect();
                Entry::Enum(set.into_iter().collect())
            }
        };
        ets.push(EtsEntry { ty, entry });
    }
    ets.sort_by(|a, b| name_cmp(&a.ty, &b.ty));
    ets.dedup_by(|b, a| name_cmp(&a.ty, &b.ty) == Ordering::Equal);

    let mut adesc: Vec<(Uid, Vec<Uid>)> = Vec::new();
    for a in s.action_ids() {
        adesc.push((uid(a.name()), a.descendants().map(uid).collect()));
    }
    let mut acts = Vec::new();
    for a in s.action_ids() {
        let me = uid(a.name());
        // Action names are distinct in a `ValidatorSchema`, so `insertMany` keeps every
        // declaration.
        let mut ancestors = Vec::new();
        for (b, ds) in &adesc {
            if ds.iter().any(|d| uid_cmp(d, &me) == Ordering::Equal) {
                ancestors.push(Uid {
                    ty: Name {
                        id: Rc::clone(&b.ty.id),
                        path: Rc::clone(&b.ty.path),
                    },
                    eid: Rc::clone(&b.eid),
                });
            }
        }
        if a.is_external() {
            return Err(EXTERNAL.to_string());
        }
        let context = match a.context() {
            Some(vt::Type::Record {
                attrs,
                open_attributes: vt::OpenTag::ClosedAttributes,
            }) => fields(attrs)?,
            _ => {
                return Err(format!(
                    "the context of action {} is not a closed record",
                    a.name()
                ));
            }
        };
        acts.push(ActsEntry {
            uid: me,
            entry: ActEntry {
                applies_to_principal: name_set(
                    a.applies_to_principals().map(entity_type).collect(),
                ),
                applies_to_resource: name_set(a.applies_to_resources().map(entity_type).collect()),
                ancestors: uid_set(ancestors),
                context,
            },
        });
    }
    acts.sort_by(|a, b| uid_cmp(&a.uid, &b.uid));
    acts.dedup_by(|b, a| uid_cmp(&a.uid, &b.uid) == Ordering::Equal);
    Ok(Schema { ets, acts })
}

fn prim(l: &ast::Literal) -> Prim {
    match l {
        ast::Literal::Bool(b) => Prim::Bool(*b),
        ast::Literal::Long(i) => Prim::Int(*i),
        ast::Literal::String(s) => Prim::Str(Rc::new(bytes(s))),
        ast::Literal::EntityUID(u) => Prim::Uid(uid(u)),
    }
}

fn var(v: &ast::Var) -> RequestVar {
    match v {
        ast::Var::Principal => RequestVar::Principal,
        ast::Var::Action => RequestVar::Action,
        ast::Var::Resource => RequestVar::Resource,
        ast::Var::Context => RequestVar::Context,
    }
}

fn binary_op(o: &ast::BinaryOp) -> BinaryOp {
    match o {
        ast::BinaryOp::Eq => BinaryOp::Eq,
        ast::BinaryOp::Less => BinaryOp::Less,
        ast::BinaryOp::LessEq => BinaryOp::LessEq,
        ast::BinaryOp::Add => BinaryOp::Add,
        ast::BinaryOp::Sub => BinaryOp::Sub,
        ast::BinaryOp::Mul => BinaryOp::Mul,
        ast::BinaryOp::In => BinaryOp::Mem,
        ast::BinaryOp::Contains => BinaryOp::Contains,
        ast::BinaryOp::ContainsAll => BinaryOp::ContainsAll,
        ast::BinaryOp::ContainsAny => BinaryOp::ContainsAny,
        ast::BinaryOp::GetTag => BinaryOp::GetTag,
        ast::BinaryOp::HasTag => BinaryOp::HasTag,
    }
}

/// `ExtensionFunctionApp.mergeName` (`CedarProto/Expr.lean:502`).
fn ext_fun(n: &ast::Name) -> Result<ExtFun, ConvErr> {
    Ok(match n.as_ref().basename().as_ref() {
        "decimal" => ExtFun::Decimal,
        "lessThan" => ExtFun::LessThan,
        "lessThanOrEqual" => ExtFun::LessThanOrEqual,
        "greaterThan" => ExtFun::GreaterThan,
        "greaterThanOrEqual" => ExtFun::GreaterThanOrEqual,
        "ip" => ExtFun::Ip,
        "isIpv4" => ExtFun::IsIpv4,
        "isIpv6" => ExtFun::IsIpv6,
        "isLoopback" => ExtFun::IsLoopback,
        "isMulticast" => ExtFun::IsMulticast,
        "isInRange" => ExtFun::IsInRange,
        "datetime" => ExtFun::Datetime,
        "duration" => ExtFun::Duration,
        "offset" => ExtFun::Offset,
        "durationSince" => ExtFun::DurationSince,
        "toDate" => ExtFun::ToDate,
        "toTime" => ExtFun::ToTime,
        "toMilliseconds" => ExtFun::ToMilliseconds,
        "toSeconds" => ExtFun::ToSeconds,
        "toMinutes" => ExtFun::ToMinutes,
        "toHours" => ExtFun::ToHours,
        "toDays" => ExtFun::ToDays,
        _ => return Err(format!("mergeName: unknown extension function {n}")),
    })
}

fn bx(e: &ast::Expr) -> Result<std::rc::Rc<Expr>, ConvErr> {
    Ok(std::rc::Rc::new(expr(e)?))
}

/// Converts the expression `e` to the kernel's `Expr`.
///
/// The result is the expression the Lean `cedarc` decodes from cedar-policy's protobuf encoding
/// of `e` (`From<&ast::Expr> for models::Expr`).
pub fn expr(e: &ast::Expr) -> Result<Expr, ConvErr> {
    Ok(match e.expr_kind() {
        ast::ExprKind::Lit(l) => Expr::Lit(prim(l)),
        ast::ExprKind::Var(v) => Expr::Var(var(v)),
        ast::ExprKind::Slot(s) => return Err(format!("slot {s} in a policy condition")),
        ast::ExprKind::Unknown(_) => return Err("unknown in a policy condition".to_string()),
        ast::ExprKind::If {
            test_expr,
            then_expr,
            else_expr,
        } => Expr::Ite(bx(test_expr)?, bx(then_expr)?, bx(else_expr)?),
        ast::ExprKind::And { left, right } => Expr::And(bx(left)?, bx(right)?),
        ast::ExprKind::Or { left, right } => Expr::Or(bx(left)?, bx(right)?),
        ast::ExprKind::UnaryApp { op, arg } => Expr::UnaryApp(
            match op {
                ast::UnaryOp::Not => UnaryOp::Not,
                ast::UnaryOp::Neg => UnaryOp::Neg,
                ast::UnaryOp::IsEmpty => UnaryOp::IsEmpty,
            },
            bx(arg)?,
        ),
        ast::ExprKind::BinaryApp { op, arg1, arg2 } => {
            Expr::BinaryApp(binary_op(op), bx(arg1)?, bx(arg2)?)
        }
        ast::ExprKind::ExtensionFunctionApp { fn_name, args } => {
            Expr::Call(ext_fun(fn_name)?, exprs(args)?)
        }
        ast::ExprKind::GetAttr { expr: x, attr } => Expr::GetAttr(bx(x)?, bytes(attr)),
        ast::ExprKind::HasAttr { expr: x, attr } => Expr::HasAttr(bx(x)?, bytes(attr)),
        ast::ExprKind::ExtHasAttr { expr: x, attrs } => Expr::ExtHasAttr(
            bx(x)?,
            bytes(attrs.first()),
            attrs.tail().iter().map(|a| bytes(a)).collect(),
        ),
        ast::ExprKind::Like { expr: x, pattern } => {
            let mut pat = Vec::new();
            for p in pattern.iter() {
                pat.push(match p {
                    ast::PatternElem::Char(c) => LikePatElem::JustChar(*c as u32),
                    ast::PatternElem::Wildcard => LikePatElem::Star,
                });
            }
            Expr::UnaryApp(UnaryOp::Like(pat), bx(x)?)
        }
        ast::ExprKind::Is {
            expr: x,
            entity_type: t,
        } => Expr::UnaryApp(UnaryOp::Is(entity_type(t)), bx(x)?),
        ast::ExprKind::Set(xs) => Expr::Set(exprs(xs)?),
        ast::ExprKind::Record(m) => {
            let mut out = Vec::new();
            for (k, v) in m.iter() {
                out.push((bytes(k), expr(v)?));
            }
            Expr::Record(out)
        }
    })
}

fn exprs(xs: &[ast::Expr]) -> Result<Vec<Expr>, ConvErr> {
    xs.iter().map(expr).collect()
}

/// `EntityUIDOrSlot.withSlot slot` of the reference Lean decodes from cedar-policy's encoding
/// of `r` (`CedarProto/EntityReference.lean:90`): the encoding of a slot has no id, the
/// decoder names it after the scope it is in.
fn uid_or_slot(r: &ast::EntityReference, slot: &str) -> UidOrSlot {
    match r {
        ast::EntityReference::EUID(u) => UidOrSlot::EntityUid(uid(u)),
        ast::EntityReference::Slot(_) => UidOrSlot::Slot(bytes(slot)),
    }
}

/// `ScopeTemplate.withSlot slot` (`CedarProto/PrincipalOrResourceConstraint.lean:292`) of
/// the scope Lean decodes from cedar-policy's encoding of `c`.
fn scope_template(c: &ast::PrincipalOrResourceConstraint, slot: &str) -> ScopeTemplate {
    match c {
        ast::PrincipalOrResourceConstraint::Any => ScopeTemplate::Any,
        ast::PrincipalOrResourceConstraint::Eq(r) => ScopeTemplate::Eq(uid_or_slot(r, slot)),
        ast::PrincipalOrResourceConstraint::In(r) => ScopeTemplate::Mem(uid_or_slot(r, slot)),
        ast::PrincipalOrResourceConstraint::Is(t) => ScopeTemplate::Is(entity_type(t)),
        ast::PrincipalOrResourceConstraint::IsIn(t, r) => {
            ScopeTemplate::IsMem(entity_type(t), uid_or_slot(r, slot))
        }
    }
}

fn action_scope(c: &ast::ActionConstraint) -> ActionScope {
    match c {
        ast::ActionConstraint::Any => ActionScope::ActionScope(Scope::Any),
        ast::ActionConstraint::Eq(u) => ActionScope::ActionScope(Scope::Eq(uid(u))),
        ast::ActionConstraint::In(us) => {
            ActionScope::ActionInAny(us.iter().map(|u| uid(u)).collect())
        }
    }
}

/// Converts the template `t` to the kernel's `Template`, and returns it with its id.
///
/// The result is what the Lean `cedarc` decodes from cedar-policy's protobuf encoding of `t`
/// (`Proto.Template.toIdAndTemplate`, `CedarProto/TemplateBody.lean:131` of cedar-spec).
pub fn template(t: &ast::Template) -> Result<(Vec<u8>, Template), ConvErr> {
    Ok((
        bytes(t.id().as_ref()),
        Template {
            effect: match t.effect() {
                ast::Effect::Permit => Effect::Permit,
                ast::Effect::Forbid => Effect::Forbid,
            },
            principal_scope: scope_template(t.principal_constraint().as_inner(), "?principal"),
            action_scope: action_scope(t.action_constraint()),
            resource_scope: scope_template(t.resource_constraint().as_inner(), "?resource"),
            condition: match t.non_scope_constraints() {
                Some(e) => vec![Condition {
                    kind: ConditionKind::When,
                    body: expr(e)?,
                }],
                None => Vec::new(),
            },
        },
    ))
}

/// Converts the policy `p` to a link of the kernel's input. A static policy gets the id of its
/// template, which is how the kernel represents static policies. The slots are bound in the
/// order `?principal`, then `?resource`.
///
/// The result is what the Lean `cedarc` decodes from cedar-policy's protobuf encoding of `p`
/// (`From<&ast::Policy> for models::Policy`, then `Proto.Policy.toTemplateLinkedPolicy`,
/// `CedarProto/Policy.lean:57` of cedar-spec). There, the slot environment is `Map.make` of the
/// bindings, which sorts them (`"?principal" < "?resource"`).
pub fn link(p: &ast::Policy) -> TemplateLinkedPolicy {
    let template_id = bytes(p.template().id().as_ref());
    let id = if p.is_static() {
        template_id.clone()
    } else {
        bytes(p.id().as_ref())
    };
    let mut slot_env = Vec::new();
    if let Some(u) = p.env().get(&ast::SlotId::principal()) {
        slot_env.push((bytes("?principal"), uid(u)));
    }
    if let Some(u) = p.env().get(&ast::SlotId::resource()) {
        slot_env.push((bytes("?resource"), uid(u)));
    }
    TemplateLinkedPolicy {
        id,
        template_id,
        slot_env,
    }
}
