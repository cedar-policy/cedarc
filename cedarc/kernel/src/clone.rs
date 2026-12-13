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

//! Clones of the kernel types, element by element (no derives).

use crate::bytecode::*;
use crate::ext::ipaddr::*;
use crate::types::*;
use alloc::boxed::Box;
use alloc::rc::Rc;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn clone_bytes(a: &Vec<u8>) -> Vec<u8> {
    let mut out = Vec::with_capacity(a.len());
    out.extend_from_slice(a);
    out
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn clone_path(a: &Vec<Vec<u8>>) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        out.push(clone_bytes(&a[i]));
        i += 1;
    }
    out
}

pub fn clone_name(n: &Name) -> Name {
    Name {
        id: clone_bytes(&n.id),
        path: clone_path(&n.path),
    }
}

pub fn clone_uid(u: &Uid) -> Uid {
    Uid {
        ty: clone_name(&u.ty),
        eid: clone_bytes(&u.eid),
    }
}

pub fn clone_prim(p: &Prim) -> Prim {
    match p {
        Prim::Bool(b) => Prim::Bool(*b),
        Prim::Int(i) => Prim::Int(*i),
        Prim::Str(s) => Prim::Str(clone_bytes(s)),
        Prim::Uid(u) => Prim::Uid(clone_uid(u)),
    }
}

pub fn clone_var(v: &Var) -> Var {
    match v {
        Var::Principal => Var::Principal,
        Var::Action => Var::Action,
        Var::Resource => Var::Resource,
        Var::Context => Var::Context,
    }
}

pub fn clone_pat_elem(p: &PatElem) -> PatElem {
    match p {
        PatElem::Star => PatElem::Star,
        PatElem::JustChar(c) => PatElem::JustChar(*c),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn clone_pattern(a: &Vec<PatElem>) -> Vec<PatElem> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        out.push(clone_pat_elem(&a[i]));
        i += 1;
    }
    out
}

pub fn clone_unary_op(o: &UnaryOp) -> UnaryOp {
    match o {
        UnaryOp::Not => UnaryOp::Not,
        UnaryOp::Neg => UnaryOp::Neg,
        UnaryOp::IsEmpty => UnaryOp::IsEmpty,
        UnaryOp::Like(p) => UnaryOp::Like(clone_pattern(p)),
        UnaryOp::Is(n) => UnaryOp::Is(clone_name(n)),
    }
}

pub fn clone_binary_op(o: &BinaryOp) -> BinaryOp {
    match o {
        BinaryOp::Eq => BinaryOp::Eq,
        BinaryOp::Mem => BinaryOp::Mem,
        BinaryOp::HasTag => BinaryOp::HasTag,
        BinaryOp::GetTag => BinaryOp::GetTag,
        BinaryOp::Less => BinaryOp::Less,
        BinaryOp::LessEq => BinaryOp::LessEq,
        BinaryOp::Add => BinaryOp::Add,
        BinaryOp::Sub => BinaryOp::Sub,
        BinaryOp::Mul => BinaryOp::Mul,
        BinaryOp::Contains => BinaryOp::Contains,
        BinaryOp::ContainsAll => BinaryOp::ContainsAll,
        BinaryOp::ContainsAny => BinaryOp::ContainsAny,
    }
}

pub fn clone_ext_fun(f: &ExtFun) -> ExtFun {
    match f {
        ExtFun::Decimal => ExtFun::Decimal,
        ExtFun::LessThan => ExtFun::LessThan,
        ExtFun::LessThanOrEqual => ExtFun::LessThanOrEqual,
        ExtFun::GreaterThan => ExtFun::GreaterThan,
        ExtFun::GreaterThanOrEqual => ExtFun::GreaterThanOrEqual,
        ExtFun::Ip => ExtFun::Ip,
        ExtFun::IsIpv4 => ExtFun::IsIpv4,
        ExtFun::IsIpv6 => ExtFun::IsIpv6,
        ExtFun::IsLoopback => ExtFun::IsLoopback,
        ExtFun::IsMulticast => ExtFun::IsMulticast,
        ExtFun::IsInRange => ExtFun::IsInRange,
        ExtFun::Datetime => ExtFun::Datetime,
        ExtFun::Duration => ExtFun::Duration,
        ExtFun::Offset => ExtFun::Offset,
        ExtFun::DurationSince => ExtFun::DurationSince,
        ExtFun::ToDate => ExtFun::ToDate,
        ExtFun::ToTime => ExtFun::ToTime,
        ExtFun::ToMilliseconds => ExtFun::ToMilliseconds,
        ExtFun::ToSeconds => ExtFun::ToSeconds,
        ExtFun::ToMinutes => ExtFun::ToMinutes,
        ExtFun::ToHours => ExtFun::ToHours,
        ExtFun::ToDays => ExtFun::ToDays,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures expr_size(r) == expr_size(*x)
    decreases x
))]
pub fn clone_expr(x: &Expr) -> Expr {
    match x {
        Expr::Lit(p) => Expr::Lit(clone_prim(p)),
        Expr::Var(v) => Expr::Var(clone_var(v)),
        Expr::Ite(a, b, c) => Expr::Ite(Rc::clone(a), Rc::clone(b), Rc::clone(c)),
        Expr::And(a, b) => Expr::And(Rc::clone(a), Rc::clone(b)),
        Expr::Or(a, b) => Expr::Or(Rc::clone(a), Rc::clone(b)),
        Expr::UnaryApp(o, a) => Expr::UnaryApp(clone_unary_op(o), Rc::clone(a)),
        Expr::BinaryApp(o, a, b) => Expr::BinaryApp(clone_binary_op(o), Rc::clone(a), Rc::clone(b)),
        Expr::GetAttr(a, s) => Expr::GetAttr(Rc::clone(a), clone_bytes(s)),
        Expr::HasAttr(a, s) => Expr::HasAttr(Rc::clone(a), clone_bytes(s)),
        Expr::ExtHasAttr(a, s, l) => Expr::ExtHasAttr(Rc::clone(a), clone_bytes(s), clone_path(l)),
        Expr::Set(xs) => Expr::Set(clone_exprs(xs)),
        Expr::Record(axs) => Expr::Record(clone_attr_exprs(axs)),
        Expr::Call(f, xs) => Expr::Call(clone_ext_fun(f), clone_exprs(xs)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures exprs_size(r@) == exprs_size(xs@)
    decreases xs
))]
pub fn clone_exprs(xs: &Vec<Expr>) -> Vec<Expr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(), out.len() == i,
            forall|k: int| 0 <= k < i ==> expr_size(#[trigger] out@[k]) == expr_size(xs@[k]),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        proof! { assert(decreases_to!(xs => xs[i as int])); }
        out.push(clone_expr(&xs[i]));
        i += 1;
    }
    proof! { lemma_exprs_size_eq(out@, xs@); }
    out
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures rec_size(r@) == rec_size(axs@)
    decreases axs
))]
pub fn clone_attr_exprs(axs: &Vec<(Vec<u8>, Expr)>) -> Vec<(Vec<u8>, Expr)> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= axs.len(), out.len() == i,
            rec_sizes_agree(out@, axs@, i as int),
        decreases axs.len() - i
    ))]
    while i < axs.len() {
        let p = &axs[i];
        proof! { assert(decreases_to!(axs => axs[i as int])); }
        out.push((clone_bytes(&p.0), clone_expr(&p.1)));
        i += 1;
    }
    proof! { lemma_rec_size_eq(out@, axs@); }
    out
}

pub fn clone_bt(b: &BoolType) -> BoolType {
    match b {
        BoolType::AnyBool => BoolType::AnyBool,
        BoolType::TT => BoolType::TT,
        BoolType::FF => BoolType::FF,
    }
}

pub fn clone_ext(e: &ExtType) -> ExtType {
    match e {
        ExtType::IpAddr => ExtType::IpAddr,
        ExtType::Decimal => ExtType::Decimal,
        ExtType::Datetime => ExtType::Datetime,
        ExtType::Duration => ExtType::Duration,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(decreases t))]
pub fn clone_cty(t: &CedarType) -> CedarType {
    match t {
        CedarType::Bool(b) => CedarType::Bool(clone_bt(b)),
        CedarType::Int => CedarType::Int,
        CedarType::Str => CedarType::Str,
        CedarType::Entity(n) => CedarType::Entity(clone_name(n)),
        CedarType::Set(s) => CedarType::Set(Box::new(clone_cty(s))),
        CedarType::Record(fs) => CedarType::Record(Rc::clone(fs)),
        CedarType::Ext(e) => CedarType::Ext(clone_ext(e)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(decreases fs))]
pub fn clone_fields(fs: &Vec<Field>) -> Vec<Field> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= fs.len(),
        decreases fs.len() - i
    ))]
    while i < fs.len() {
        let f = &fs[i];
        proof! { assert(decreases_to!(fs => fs[i as int])); }
        out.push(Field {
            attr: clone_bytes(&f.attr),
            required: f.required,
            ty: clone_cty(&f.ty),
        });
        i += 1;
    }
    out
}

pub fn clone_field(f: &Field) -> Field {
    Field {
        attr: clone_bytes(&f.attr),
        required: f.required,
        ty: clone_cty(&f.ty),
    }
}

pub fn clone_key(k: &Key) -> Key {
    match k {
        Key::Attr(a) => Key::Attr(clone_bytes(a)),
        Key::Tag(x) => Key::Tag(clone_expr(x)),
    }
}

pub fn clone_cap(c: &Cap) -> Cap {
    Cap {
        e: clone_expr(&c.e),
        k: clone_key(&c.k),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn clone_caps(cs: &Vec<Cap>) -> Vec<Cap> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= cs.len(),
        decreases cs.len() - i
    ))]
    while i < cs.len() {
        out.push(clone_cap(&cs[i]));
        i += 1;
    }
    out
}

pub fn clone_read(r: &Read) -> Read {
    Read {
        e: clone_expr(&r.e),
        a: clone_bytes(&r.a),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn clone_reads(rs: &Vec<Read>) -> Vec<Read> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rs.len(),
        decreases rs.len() - i
    ))]
    while i < rs.len() {
        out.push(clone_read(&rs[i]));
        i += 1;
    }
    out
}

pub fn clone_reads_opt(r: &Option<Vec<Read>>) -> Option<Vec<Read>> {
    match r {
        Some(rs) => Some(clone_reads(rs)),
        None => None,
    }
}

pub fn clone_slim(s: &Slim) -> Slim {
    Slim {
        ty: clone_cty(&s.ty),
        safe: s.safe,
        reads: clone_reads_opt(&s.reads),
        guards: clone_reads(&s.guards),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn clone_names(ns: &Vec<Name>) -> Vec<Name> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ns.len(),
        decreases ns.len() - i
    ))]
    while i < ns.len() {
        out.push(clone_name(&ns[i]));
        i += 1;
    }
    out
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn clone_uids(us: &Vec<Uid>) -> Vec<Uid> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= us.len(),
        decreases us.len() - i
    ))]
    while i < us.len() {
        out.push(clone_uid(&us[i]));
        i += 1;
    }
    out
}

pub fn clone_cty_opt(t: &Option<CedarType>) -> Option<CedarType> {
    match t {
        Some(t) => Some(clone_cty(t)),
        None => None,
    }
}

pub fn clone_entry(e: &Entry) -> Entry {
    match e {
        Entry::Standard(s) => Entry::Standard(StdEntry {
            ancestors: clone_names(&s.ancestors),
            attrs: clone_fields(&s.attrs),
            tags: clone_cty_opt(&s.tags),
        }),
        Entry::Enum(eids) => Entry::Enum(clone_path(eids)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn clone_ets(ets: &Vec<EtsEntry>) -> Vec<EtsEntry> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ets.len(),
        decreases ets.len() - i
    ))]
    while i < ets.len() {
        let e = &ets[i];
        out.push(EtsEntry {
            ty: clone_name(&e.ty),
            entry: clone_entry(&e.entry),
        });
        i += 1;
    }
    out
}

pub fn clone_act_entry(e: &ActEntry) -> ActEntry {
    ActEntry {
        applies_to_principal: clone_names(&e.applies_to_principal),
        applies_to_resource: clone_names(&e.applies_to_resource),
        ancestors: clone_uids(&e.ancestors),
        context: clone_fields(&e.context),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn clone_acts(acts: &Vec<ActsEntry>) -> Vec<ActsEntry> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= acts.len(),
        decreases acts.len() - i
    ))]
    while i < acts.len() {
        let a = &acts[i];
        out.push(ActsEntry {
            uid: clone_uid(&a.uid),
            entry: clone_act_entry(&a.entry),
        });
        i += 1;
    }
    out
}

pub fn clone_request_type(r: &RequestType) -> RequestType {
    RequestType {
        principal: clone_name(&r.principal),
        action: clone_uid(&r.action),
        resource: clone_name(&r.resource),
        context: Rc::clone(&r.context),
    }
}

pub fn clone_env(env: &Env) -> Env {
    Env {
        ets: Rc::clone(&env.ets),
        acts: Rc::clone(&env.acts),
        reqty: Rc::clone(&env.reqty),
    }
}

pub fn clone_ext_op(o: &ExtOp) -> ExtOp {
    match o {
        ExtOp::Offset => ExtOp::Offset,
        ExtOp::DurationSince => ExtOp::DurationSince,
        ExtOp::DecimalLt => ExtOp::DecimalLt,
        ExtOp::DecimalLe => ExtOp::DecimalLe,
        ExtOp::DecimalGt => ExtOp::DecimalGt,
        ExtOp::DecimalGe => ExtOp::DecimalGe,
        ExtOp::ToMilliseconds => ExtOp::ToMilliseconds,
        ExtOp::ToSeconds => ExtOp::ToSeconds,
        ExtOp::ToMinutes => ExtOp::ToMinutes,
        ExtOp::ToHours => ExtOp::ToHours,
        ExtOp::ToDays => ExtOp::ToDays,
        ExtOp::ToTime => ExtOp::ToTime,
        ExtOp::ToDate => ExtOp::ToDate,
        ExtOp::IsIpv4 => ExtOp::IsIpv4,
        ExtOp::IsIpv6 => ExtOp::IsIpv6,
        ExtOp::IsLoopback => ExtOp::IsLoopback,
        ExtOp::IsMulticast => ExtOp::IsMulticast,
        ExtOp::IsInRange(n) => ExtOp::IsInRange(*n),
    }
}

pub fn clone_attr_hint(h: &AttrHint) -> AttrHint {
    match h {
        AttrHint::None => AttrHint::None,
        AttrHint::Pos(i) => AttrHint::Pos(*i),
        AttrHint::Ety(t) => AttrHint::Ety(clone_name(t)),
    }
}

pub fn clone_num_kind(k: &NumKind) -> NumKind {
    match k {
        NumKind::Decimal => NumKind::Decimal,
        NumKind::Datetime => NumKind::Datetime,
        NumKind::Duration => NumKind::Duration,
    }
}

pub fn clone_error(e: &Error) -> Error {
    match e {
        Error::EntityDoesNotExist => Error::EntityDoesNotExist,
        Error::AttrDoesNotExist => Error::AttrDoesNotExist,
        Error::TagDoesNotExist => Error::TagDoesNotExist,
        Error::TypeError => Error::TypeError,
        Error::ArithBoundsError => Error::ArithBoundsError,
        Error::ExtensionError => Error::ExtensionError,
    }
}

pub fn clone_opt_u8(p: &Option<u8>) -> Option<u8> {
    match p {
        None => None,
        Some(x) => Some(*x),
    }
}

pub fn clone_ip_net(n: &IpNet) -> IpNet {
    match n {
        IpNet::V4(c) => IpNet::V4(Cidr4 {
            addr: c.addr,
            pre: clone_opt_u8(&c.pre),
        }),
        IpNet::V6(c) => IpNet::V6(Cidr6 {
            addr: c.addr,
            pre: clone_opt_u8(&c.pre),
        }),
    }
}

pub fn clone_lit(l: &Lit) -> Lit {
    match l {
        Lit::Str(s) => Lit::Str(clone_bytes(s)),
        Lit::Uid(u) => Lit::Uid(clone_uid(u)),
        Lit::Ip(n) => Lit::Ip(clone_ip_net(n)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn clone_lits(a: &Vec<Lit>) -> Vec<Lit> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        out.push(clone_lit(&a[i]));
        i += 1;
    }
    out
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn clone_jmp_tbl(a: &Vec<(usize, usize)>) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        out.push((a[i].0, a[i].1));
        i += 1;
    }
    out
}

pub fn clone_instr(x: &Instr) -> Instr {
    match x {
        Instr::PushBool(b) => Instr::PushBool(*b),
        Instr::PushInt(i) => Instr::PushInt(*i),
        Instr::PushNum(k, i) => Instr::PushNum(clone_num_kind(k), *i),
        Instr::PushStr(l) => Instr::PushStr(*l),
        Instr::PushUid(l) => Instr::PushUid(*l),
        Instr::PushIp(l) => Instr::PushIp(*l),
        Instr::LoadVar(v) => Instr::LoadVar(clone_var(v)),
        Instr::Jmp(t) => Instr::Jmp(*t),
        Instr::JmpIfFalse(t) => Instr::JmpIfFalse(*t),
        Instr::JmpIfTrue(t) => Instr::JmpIfTrue(*t),
        Instr::JmpAct(v, tbl, d) => Instr::JmpAct(clone_var(v), clone_jmp_tbl(tbl), *d),
        Instr::Not => Instr::Not,
        Instr::Neg => Instr::Neg,
        Instr::IsEmpty => Instr::IsEmpty,
        Instr::IsType(t) => Instr::IsType(clone_name(t)),
        Instr::Like(p) => Instr::Like(clone_pattern(p)),
        Instr::Eq => Instr::Eq,
        Instr::Less => Instr::Less,
        Instr::LessEq => Instr::LessEq,
        Instr::Add => Instr::Add,
        Instr::Sub => Instr::Sub,
        Instr::Mul => Instr::Mul,
        Instr::Mem => Instr::Mem,
        Instr::Contains => Instr::Contains,
        Instr::ContainsAll => Instr::ContainsAll,
        Instr::ContainsAny => Instr::ContainsAny,
        Instr::HasTag => Instr::HasTag,
        Instr::GetTag => Instr::GetTag,
        Instr::GetAttr(a, h) => Instr::GetAttr(clone_bytes(a), clone_attr_hint(h)),
        Instr::HasAttr(a) => Instr::HasAttr(clone_bytes(a)),
        Instr::HasAttrs(a, r) => Instr::HasAttrs(clone_bytes(a), clone_path(r)),
        Instr::MkSet(n) => Instr::MkSet(*n),
        Instr::MkRecord(ks) => Instr::MkRecord(clone_path(ks)),
        Instr::Ext(o) => Instr::Ext(clone_ext_op(o)),
        Instr::Raise(e) => Instr::Raise(clone_error(e)),
        Instr::Dup(k) => Instr::Dup(*k),
        Instr::Nip => Instr::Nip,
        Instr::Ret => Instr::Ret,
        Instr::SetRes(k) => Instr::SetRes(*k),
        Instr::SetErr(k) => Instr::SetErr(*k),
        Instr::TryBeg(t) => Instr::TryBeg(*t),
        Instr::TryEnd => Instr::TryEnd,
        Instr::Pick(d) => Instr::Pick(*d),
        Instr::Halt => Instr::Halt,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn clone_instrs(a: &Vec<Instr>) -> Vec<Instr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        out.push(clone_instr(&a[i]));
        i += 1;
    }
    out
}

pub fn clone_scope(s: &Scope) -> Scope {
    match s {
        Scope::Any => Scope::Any,
        Scope::Eq(u) => Scope::Eq(clone_uid(u)),
        Scope::Mem(u) => Scope::Mem(clone_uid(u)),
        Scope::Is(n) => Scope::Is(clone_name(n)),
        Scope::IsMem(n, u) => Scope::IsMem(clone_name(n), clone_uid(u)),
    }
}

pub fn clone_action_scope(s: &ActionScope) -> ActionScope {
    match s {
        ActionScope::ActionScope(sc) => ActionScope::ActionScope(clone_scope(sc)),
        ActionScope::ActionInAny(us) => ActionScope::ActionInAny(clone_uids(us)),
    }
}

pub fn clone_condition_kind(k: &ConditionKind) -> ConditionKind {
    match k {
        ConditionKind::When => ConditionKind::When,
        ConditionKind::Unless => ConditionKind::Unless,
    }
}

pub fn clone_effect(e: &Effect) -> Effect {
    match e {
        Effect::Permit => Effect::Permit,
        Effect::Forbid => Effect::Forbid,
    }
}

pub fn clone_condition(c: &Condition) -> Condition {
    Condition {
        kind: clone_condition_kind(&c.kind),
        body: clone_expr(&c.body),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn clone_conditions(cs: &Vec<Condition>) -> Vec<Condition> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= cs.len(),
        decreases cs.len() - i
    ))]
    while i < cs.len() {
        out.push(clone_condition(&cs[i]));
        i += 1;
    }
    out
}

/// A policy with the conditions `cs`, its other fields cloned from `p`.
pub fn with_conditions(p: &Policy, cs: Vec<Condition>) -> Policy {
    Policy {
        id: clone_bytes(&p.id),
        effect: clone_effect(&p.effect),
        principal_scope: clone_scope(&p.principal_scope),
        action_scope: clone_action_scope(&p.action_scope),
        resource_scope: clone_scope(&p.resource_scope),
        condition: cs,
    }
}

pub fn clone_policy(p: &Policy) -> Policy {
    with_conditions(p, clone_conditions(&p.condition))
}
