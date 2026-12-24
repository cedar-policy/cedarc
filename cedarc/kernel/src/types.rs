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

//! The kernel types of the typing pass: Lean's `Expr`, `Policy`, `CedarType`, the
//! schema and type environment, and the slim annotations and `MTypedExpr` of
//! `MergedTyping.lean`, as `Box`/`Vec` trees. Strings are UTF-8 bytes; a `Map` or `Set`
//! is a `Vec` in the order of its list.

use alloc::boxed::Box;
use alloc::rc::Rc;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub struct Name {
    pub id: Rc<Vec<u8>>,
    pub path: Rc<Vec<Vec<u8>>>,
}

pub struct Uid {
    pub ty: Name,
    pub eid: Rc<Vec<u8>>,
}

pub enum Prim {
    Bool(bool),
    Int(i64),
    Str(Rc<Vec<u8>>),
    Uid(Uid),
}

/// A variable of the request, Cedar's `Var`.
pub enum RequestVar {
    Principal,
    Action,
    Resource,
    Context,
}

/// An element of a `like` pattern, Cedar's `PatElem`; a character is its code point (`Char.val`).
pub enum LikePatElem {
    Star,
    JustChar(u32),
}

pub enum UnaryOp {
    Not,
    Neg,
    IsEmpty,
    Like(Vec<LikePatElem>),
    Is(Name),
}

pub enum BinaryOp {
    Eq,
    Mem,
    HasTag,
    GetTag,
    Less,
    LessEq,
    Add,
    Sub,
    Mul,
    Contains,
    ContainsAll,
    ContainsAny,
}

pub enum ExtFun {
    Decimal,
    LessThan,
    LessThanOrEqual,
    GreaterThan,
    GreaterThanOrEqual,
    Ip,
    IsIpv4,
    IsIpv6,
    IsLoopback,
    IsMulticast,
    IsInRange,
    Datetime,
    Duration,
    Offset,
    DurationSince,
    ToDate,
    ToTime,
    ToMilliseconds,
    ToSeconds,
    ToMinutes,
    ToHours,
    ToDays,
}

pub enum Expr {
    Lit(Prim),
    Var(RequestVar),
    Ite(Rc<Expr>, Rc<Expr>, Rc<Expr>),
    And(Rc<Expr>, Rc<Expr>),
    Or(Rc<Expr>, Rc<Expr>),
    UnaryApp(UnaryOp, Rc<Expr>),
    BinaryApp(BinaryOp, Rc<Expr>, Rc<Expr>),
    GetAttr(Rc<Expr>, Vec<u8>),
    HasAttr(Rc<Expr>, Vec<u8>),
    ExtHasAttr(Rc<Expr>, Vec<u8>, Vec<Vec<u8>>),
    Set(Vec<Expr>),
    Record(Vec<(Vec<u8>, Expr)>),
    Call(ExtFun, Vec<Expr>),
}

pub enum Effect {
    Permit,
    Forbid,
}

pub enum Scope {
    Any,
    Eq(Uid),
    Mem(Uid),
    Is(Name),
    IsMem(Name, Uid),
}

pub enum ActionScope {
    ActionScope(Scope),
    ActionInAny(Vec<Uid>),
}

pub enum ConditionKind {
    When,
    Unless,
}

pub struct Condition {
    pub kind: ConditionKind,
    pub body: Expr,
}

/// `Policy`; the principal and resource scopes are the `Scope`s inside
/// `PrincipalScope.principalScope` and `ResourceScope.resourceScope`.
pub struct Policy {
    pub id: Vec<u8>,
    pub effect: Effect,
    pub principal_scope: Scope,
    pub action_scope: ActionScope,
    pub resource_scope: Scope,
    pub condition: Vec<Condition>,
}

pub enum BoolType {
    AnyBool,
    TT,
    FF,
}

pub enum ExtType {
    IpAddr,
    Decimal,
    Datetime,
    Duration,
}

pub enum CedarType {
    Bool(BoolType),
    Int,
    Str,
    Entity(Name),
    Set(Box<CedarType>),
    Record(Rc<Vec<Field>>),
    Ext(ExtType),
}

/// One field of a record type: `(attr, .required ty)` or `(attr, .optional ty)` (a
/// `QualifiedType` is `required` and `ty`).
pub struct Field {
    pub attr: Vec<u8>,
    pub required: bool,
    pub ty: CedarType,
}

/// `StandardSchemaEntry`.
pub struct StdEntry {
    pub ancestors: Vec<Name>,
    pub attrs: Vec<Field>,
    pub tags: Option<CedarType>,
}

/// `EntitySchemaEntry`.
pub enum Entry {
    Standard(StdEntry),
    Enum(Vec<Vec<u8>>),
}

/// One entry of an `EntitySchema`.
pub struct EtsEntry {
    pub ty: Name,
    pub entry: Entry,
}

/// `ActionSchemaEntry`.
pub struct ActEntry {
    pub applies_to_principal: Vec<Name>,
    pub applies_to_resource: Vec<Name>,
    pub ancestors: Vec<Uid>,
    pub context: Vec<Field>,
}

/// One entry of an `ActionSchema`.
pub struct ActsEntry {
    pub uid: Uid,
    pub entry: ActEntry,
}

pub struct Schema {
    pub ets: Vec<EtsEntry>,
    pub acts: Vec<ActsEntry>,
}

pub struct RequestType {
    pub principal: Name,
    pub action: Uid,
    pub resource: Name,
    pub context: Rc<Vec<Field>>,
}

/// `TypeEnv`.
/// `ets` and `acts` are those of the schema, shared by all the environments of
/// `Schema.environments`.
pub struct Env {
    pub ets: Rc<Vec<EtsEntry>>,
    pub acts: Rc<Vec<ActsEntry>>,
    pub reqty: Rc<RequestType>,
}

pub enum Key {
    Attr(Vec<u8>),
    Tag(Expr),
}

pub struct Cap {
    pub e: Expr,
    pub k: Key,
}

/// An `(Expr × Attr)` of `readsT`/`guardsT`.
pub struct Read {
    pub e: Expr,
    pub a: Vec<u8>,
}

pub struct Slim {
    pub ty: CedarType,
    pub safe: bool,
    pub reads: Option<Vec<Read>>,
    pub guards: Vec<Read>,
}

/// A node's result in one environment (`Option ResultType`): dead, an error,
/// or typed (the slim annotation, `toExpr` of the typed expression, the
/// capabilities).
pub enum Out {
    Dead,
    Error,
    Typed(Rc<Slim>, Expr, Vec<Cap>),
}

/// `Ann`: `none`, `some (.error ())`, `some (.ok s)`.
pub enum Ann {
    Dead,
    Error,
    Typed(Rc<Slim>),
}

/// One environment's input at a node (`AIn Expr` without the environment).
pub enum In {
    Dead,
    Live(Expr, Vec<Cap>),
}

pub enum MTypedExpr {
    Lit(Prim, Vec<Ann>),
    Var(RequestVar, Vec<Ann>),
    Ite(Box<MTypedExpr>, Box<MTypedExpr>, Box<MTypedExpr>, Vec<Ann>),
    And(Box<MTypedExpr>, Box<MTypedExpr>, Vec<Ann>),
    Or(Box<MTypedExpr>, Box<MTypedExpr>, Vec<Ann>),
    UnaryApp(UnaryOp, Box<MTypedExpr>, Vec<Ann>),
    BinaryApp(BinaryOp, Box<MTypedExpr>, Box<MTypedExpr>, Vec<Ann>),
    GetAttr(Box<MTypedExpr>, Vec<u8>, Vec<Ann>),
    HasAttr(Box<MTypedExpr>, Vec<u8>, Vec<Ann>),
    ExtHasAttr(Box<MTypedExpr>, Vec<u8>, Vec<Vec<u8>>, Vec<Ann>),
    Set(Vec<MTypedExpr>, Vec<Ann>),
    Record(Vec<(Vec<u8>, MTypedExpr)>, Vec<Ann>),
    Call(ExtFun, Vec<MTypedExpr>, Vec<Ann>),
}

// Sizes of `Expr` trees, for the termination measures of passes that recurse on two
// siblings or on a copy.
#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn expr_size(x: Expr) -> nat
    decreases x
{
    match x {
        Expr::Lit(_) => 1,
        Expr::Var(_) => 1,
        Expr::Ite(a, b, c) => 1 + expr_size(*a) + expr_size(*b) + expr_size(*c),
        Expr::And(a, b) => 1 + expr_size(*a) + expr_size(*b),
        Expr::Or(a, b) => 1 + expr_size(*a) + expr_size(*b),
        Expr::UnaryApp(_, a) => 1 + expr_size(*a),
        Expr::BinaryApp(_, a, b) => 1 + expr_size(*a) + expr_size(*b),
        Expr::GetAttr(a, _) => 1 + expr_size(*a),
        Expr::HasAttr(a, _) => 1 + expr_size(*a),
        Expr::ExtHasAttr(a, _, _) => 1 + expr_size(*a),
        Expr::Set(xs) => 1 + exprs_size(xs@),
        Expr::Record(axs) => 1 + rec_size(axs@),
        Expr::Call(_, xs) => 1 + exprs_size(xs@),
    }
}

pub open spec fn exprs_size(s: Seq<Expr>) -> nat
    decreases s
{
    if s.len() == 0 {
        0
    } else {
        exprs_size(s.drop_last()) + expr_size(s.last())
    }
}

pub open spec fn rec_size(s: Seq<(Vec<u8>, Expr)>) -> nat
    decreases s
{
    if s.len() == 0 {
        0
    } else {
        rec_size(s.drop_last()) + expr_size(s.last().1)
    }
}

pub proof fn lemma_exprs_size_index(s: Seq<Expr>, i: int)
    requires 0 <= i < s.len()
    ensures expr_size(s[i]) <= exprs_size(s)
    decreases s.len()
{
    if i < s.len() - 1 {
        lemma_exprs_size_index(s.drop_last(), i);
    }
}

pub proof fn lemma_rec_size_index(s: Seq<(Vec<u8>, Expr)>, i: int)
    requires 0 <= i < s.len()
    ensures expr_size(s[i].1) <= rec_size(s)
    decreases s.len()
{
    if i < s.len() - 1 {
        lemma_rec_size_index(s.drop_last(), i);
    }
}

pub proof fn lemma_exprs_size_eq(s: Seq<Expr>, t: Seq<Expr>)
    requires
        s.len() == t.len(),
        forall|k: int| 0 <= k < s.len() ==> expr_size(#[trigger] s[k]) == expr_size(t[k]),
    ensures exprs_size(s) == exprs_size(t)
    decreases s.len()
{
    if s.len() > 0 {
        lemma_exprs_size_eq(s.drop_last(), t.drop_last());
    }
}

pub open spec fn rec_sizes_agree(s: Seq<(Vec<u8>, Expr)>, t: Seq<(Vec<u8>, Expr)>, n: int) -> bool {
    forall|k: int| 0 <= k < n ==> expr_size(#[trigger] s[k].1) == expr_size(t[k].1)
}

pub proof fn lemma_rec_size_eq(s: Seq<(Vec<u8>, Expr)>, t: Seq<(Vec<u8>, Expr)>)
    requires
        s.len() == t.len(),
        rec_sizes_agree(s, t, s.len() as int),
    ensures rec_size(s) == rec_size(t)
    decreases s.len()
{
    if s.len() > 0 {
        lemma_rec_size_eq(s.drop_last(), t.drop_last());
    }
}

} // verus!
