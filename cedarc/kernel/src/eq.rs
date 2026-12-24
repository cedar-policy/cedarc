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

//! Structural equality on the kernel types (`==` of the Lean types, which derive
//! `DecidableEq`).

use crate::bytecode::*;
use crate::ext::ipaddr::*;
use crate::types::*;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn bytes_eq(a: &Vec<u8>, b: &Vec<u8>) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(), a.len() == b.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn path_eq(a: &Vec<Vec<u8>>, b: &Vec<Vec<u8>>) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(), a.len() == b.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        if !bytes_eq(&a[i], &b[i]) {
            return false;
        }
        i += 1;
    }
    true
}

pub fn name_eq(a: &Name, b: &Name) -> bool {
    bytes_eq(&a.id, &b.id) && path_eq(&a.path, &b.path)
}

pub fn uid_eq(a: &Uid, b: &Uid) -> bool {
    name_eq(&a.ty, &b.ty) && bytes_eq(&a.eid, &b.eid)
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn uids_eq(a: &Vec<Uid>, b: &Vec<Uid>) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(), a.len() == b.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        if !uid_eq(&a[i], &b[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// `==` on `List EntityType`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn names_eq(a: &Vec<Name>, b: &Vec<Name>) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(), a.len() == b.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        if !name_eq(&a[i], &b[i]) {
            return false;
        }
        i += 1;
    }
    true
}

pub fn prim_eq(a: &Prim, b: &Prim) -> bool {
    match a {
        Prim::Bool(x) => match b {
            Prim::Bool(y) => *x == *y,
            _ => false,
        },
        Prim::Int(x) => match b {
            Prim::Int(y) => *x == *y,
            _ => false,
        },
        Prim::Str(x) => match b {
            Prim::Str(y) => bytes_eq(x, y),
            _ => false,
        },
        Prim::Uid(x) => match b {
            Prim::Uid(y) => uid_eq(x, y),
            _ => false,
        },
    }
}

pub fn var_eq(a: &RequestVar, b: &RequestVar) -> bool {
    match a {
        RequestVar::Principal => match b {
            RequestVar::Principal => true,
            _ => false,
        },
        RequestVar::Action => match b {
            RequestVar::Action => true,
            _ => false,
        },
        RequestVar::Resource => match b {
            RequestVar::Resource => true,
            _ => false,
        },
        RequestVar::Context => match b {
            RequestVar::Context => true,
            _ => false,
        },
    }
}

pub fn pat_elem_eq(a: &LikePatElem, b: &LikePatElem) -> bool {
    match a {
        LikePatElem::Star => match b {
            LikePatElem::Star => true,
            _ => false,
        },
        LikePatElem::JustChar(x) => match b {
            LikePatElem::JustChar(y) => *x == *y,
            _ => false,
        },
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn pattern_eq(a: &Vec<LikePatElem>, b: &Vec<LikePatElem>) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(), a.len() == b.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        if !pat_elem_eq(&a[i], &b[i]) {
            return false;
        }
        i += 1;
    }
    true
}

pub fn unary_op_eq(a: &UnaryOp, b: &UnaryOp) -> bool {
    match a {
        UnaryOp::Not => match b {
            UnaryOp::Not => true,
            _ => false,
        },
        UnaryOp::Neg => match b {
            UnaryOp::Neg => true,
            _ => false,
        },
        UnaryOp::IsEmpty => match b {
            UnaryOp::IsEmpty => true,
            _ => false,
        },
        UnaryOp::Like(p) => match b {
            UnaryOp::Like(q) => pattern_eq(p, q),
            _ => false,
        },
        UnaryOp::Is(n) => match b {
            UnaryOp::Is(m) => name_eq(n, m),
            _ => false,
        },
    }
}

pub fn binary_op_eq(a: &BinaryOp, b: &BinaryOp) -> bool {
    match a {
        BinaryOp::Eq => match b {
            BinaryOp::Eq => true,
            _ => false,
        },
        BinaryOp::Mem => match b {
            BinaryOp::Mem => true,
            _ => false,
        },
        BinaryOp::HasTag => match b {
            BinaryOp::HasTag => true,
            _ => false,
        },
        BinaryOp::GetTag => match b {
            BinaryOp::GetTag => true,
            _ => false,
        },
        BinaryOp::Less => match b {
            BinaryOp::Less => true,
            _ => false,
        },
        BinaryOp::LessEq => match b {
            BinaryOp::LessEq => true,
            _ => false,
        },
        BinaryOp::Add => match b {
            BinaryOp::Add => true,
            _ => false,
        },
        BinaryOp::Sub => match b {
            BinaryOp::Sub => true,
            _ => false,
        },
        BinaryOp::Mul => match b {
            BinaryOp::Mul => true,
            _ => false,
        },
        BinaryOp::Contains => match b {
            BinaryOp::Contains => true,
            _ => false,
        },
        BinaryOp::ContainsAll => match b {
            BinaryOp::ContainsAll => true,
            _ => false,
        },
        BinaryOp::ContainsAny => match b {
            BinaryOp::ContainsAny => true,
            _ => false,
        },
    }
}

pub fn ext_fun_eq(a: &ExtFun, b: &ExtFun) -> bool {
    match a {
        ExtFun::Decimal => match b {
            ExtFun::Decimal => true,
            _ => false,
        },
        ExtFun::LessThan => match b {
            ExtFun::LessThan => true,
            _ => false,
        },
        ExtFun::LessThanOrEqual => match b {
            ExtFun::LessThanOrEqual => true,
            _ => false,
        },
        ExtFun::GreaterThan => match b {
            ExtFun::GreaterThan => true,
            _ => false,
        },
        ExtFun::GreaterThanOrEqual => match b {
            ExtFun::GreaterThanOrEqual => true,
            _ => false,
        },
        ExtFun::Ip => match b {
            ExtFun::Ip => true,
            _ => false,
        },
        ExtFun::IsIpv4 => match b {
            ExtFun::IsIpv4 => true,
            _ => false,
        },
        ExtFun::IsIpv6 => match b {
            ExtFun::IsIpv6 => true,
            _ => false,
        },
        ExtFun::IsLoopback => match b {
            ExtFun::IsLoopback => true,
            _ => false,
        },
        ExtFun::IsMulticast => match b {
            ExtFun::IsMulticast => true,
            _ => false,
        },
        ExtFun::IsInRange => match b {
            ExtFun::IsInRange => true,
            _ => false,
        },
        ExtFun::Datetime => match b {
            ExtFun::Datetime => true,
            _ => false,
        },
        ExtFun::Duration => match b {
            ExtFun::Duration => true,
            _ => false,
        },
        ExtFun::Offset => match b {
            ExtFun::Offset => true,
            _ => false,
        },
        ExtFun::DurationSince => match b {
            ExtFun::DurationSince => true,
            _ => false,
        },
        ExtFun::ToDate => match b {
            ExtFun::ToDate => true,
            _ => false,
        },
        ExtFun::ToTime => match b {
            ExtFun::ToTime => true,
            _ => false,
        },
        ExtFun::ToMilliseconds => match b {
            ExtFun::ToMilliseconds => true,
            _ => false,
        },
        ExtFun::ToSeconds => match b {
            ExtFun::ToSeconds => true,
            _ => false,
        },
        ExtFun::ToMinutes => match b {
            ExtFun::ToMinutes => true,
            _ => false,
        },
        ExtFun::ToHours => match b {
            ExtFun::ToHours => true,
            _ => false,
        },
        ExtFun::ToDays => match b {
            ExtFun::ToDays => true,
            _ => false,
        },
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(decreases a))]
pub fn expr_eq(a: &Expr, b: &Expr) -> bool {
    match a {
        Expr::Lit(p) => match b {
            Expr::Lit(q) => prim_eq(p, q),
            _ => false,
        },
        Expr::Var(v) => match b {
            Expr::Var(w) => var_eq(v, w),
            _ => false,
        },
        Expr::Ite(a1, a2, a3) => match b {
            Expr::Ite(b1, b2, b3) => expr_eq(a1, b1) && expr_eq(a2, b2) && expr_eq(a3, b3),
            _ => false,
        },
        Expr::And(a1, a2) => match b {
            Expr::And(b1, b2) => expr_eq(a1, b1) && expr_eq(a2, b2),
            _ => false,
        },
        Expr::Or(a1, a2) => match b {
            Expr::Or(b1, b2) => expr_eq(a1, b1) && expr_eq(a2, b2),
            _ => false,
        },
        Expr::UnaryApp(o, a1) => match b {
            Expr::UnaryApp(p, b1) => unary_op_eq(o, p) && expr_eq(a1, b1),
            _ => false,
        },
        Expr::BinaryApp(o, a1, a2) => match b {
            Expr::BinaryApp(p, b1, b2) => binary_op_eq(o, p) && expr_eq(a1, b1) && expr_eq(a2, b2),
            _ => false,
        },
        Expr::GetAttr(a1, s) => match b {
            Expr::GetAttr(b1, t) => expr_eq(a1, b1) && bytes_eq(s, t),
            _ => false,
        },
        Expr::HasAttr(a1, s) => match b {
            Expr::HasAttr(b1, t) => expr_eq(a1, b1) && bytes_eq(s, t),
            _ => false,
        },
        Expr::ExtHasAttr(a1, s, l) => match b {
            Expr::ExtHasAttr(b1, t, m) => expr_eq(a1, b1) && bytes_eq(s, t) && path_eq(l, m),
            _ => false,
        },
        Expr::Set(xs) => match b {
            Expr::Set(ys) => exprs_eq(xs, ys),
            _ => false,
        },
        Expr::Record(xs) => match b {
            Expr::Record(ys) => attr_exprs_eq(xs, ys),
            _ => false,
        },
        Expr::Call(f, xs) => match b {
            Expr::Call(g, ys) => ext_fun_eq(f, g) && exprs_eq(xs, ys),
            _ => false,
        },
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(decreases a))]
pub fn exprs_eq(a: &Vec<Expr>, b: &Vec<Expr>) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(), a.len() == b.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        proof! { assert(decreases_to!(a => a[i as int])); }
        if !expr_eq(&a[i], &b[i]) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(decreases p))]
pub fn attr_expr_eq(p: &(Vec<u8>, Expr), q: &(Vec<u8>, Expr)) -> bool {
    bytes_eq(&p.0, &q.0) && expr_eq(&p.1, &q.1)
}

#[cfg_attr(verus_keep_ghost, verus_spec(decreases a))]
pub fn attr_exprs_eq(a: &Vec<(Vec<u8>, Expr)>, b: &Vec<(Vec<u8>, Expr)>) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(), a.len() == b.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        proof! { assert(decreases_to!(a => a[i as int])); }
        if !attr_expr_eq(&a[i], &b[i]) {
            return false;
        }
        i += 1;
    }
    true
}

pub fn bt_eq(a: &BoolType, b: &BoolType) -> bool {
    match a {
        BoolType::AnyBool => match b {
            BoolType::AnyBool => true,
            _ => false,
        },
        BoolType::TT => match b {
            BoolType::TT => true,
            _ => false,
        },
        BoolType::FF => match b {
            BoolType::FF => true,
            _ => false,
        },
    }
}

pub fn ext_eq(a: &ExtType, b: &ExtType) -> bool {
    match a {
        ExtType::IpAddr => match b {
            ExtType::IpAddr => true,
            _ => false,
        },
        ExtType::Decimal => match b {
            ExtType::Decimal => true,
            _ => false,
        },
        ExtType::Datetime => match b {
            ExtType::Datetime => true,
            _ => false,
        },
        ExtType::Duration => match b {
            ExtType::Duration => true,
            _ => false,
        },
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(decreases a))]
pub fn cty_eq(a: &CedarType, b: &CedarType) -> bool {
    match a {
        CedarType::Bool(x) => match b {
            CedarType::Bool(y) => bt_eq(x, y),
            _ => false,
        },
        CedarType::Int => match b {
            CedarType::Int => true,
            _ => false,
        },
        CedarType::Str => match b {
            CedarType::Str => true,
            _ => false,
        },
        CedarType::Entity(x) => match b {
            CedarType::Entity(y) => name_eq(x, y),
            _ => false,
        },
        CedarType::Set(x) => match b {
            CedarType::Set(y) => cty_eq(x, y),
            _ => false,
        },
        CedarType::Record(x) => match b {
            CedarType::Record(y) => fields_eq(x, y),
            _ => false,
        },
        CedarType::Ext(x) => match b {
            CedarType::Ext(y) => ext_eq(x, y),
            _ => false,
        },
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(decreases a))]
pub fn fields_eq(a: &Vec<Field>, b: &Vec<Field>) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(), a.len() == b.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        let fa = &a[i];
        let fb = &b[i];
        proof! { assert(decreases_to!(a => a[i as int])); }
        if !(bytes_eq(&fa.attr, &fb.attr) && fa.required == fb.required && cty_eq(&fa.ty, &fb.ty)) {
            return false;
        }
        i += 1;
    }
    true
}

pub fn key_eq(a: &Key, b: &Key) -> bool {
    match a {
        Key::Attr(x) => match b {
            Key::Attr(y) => bytes_eq(x, y),
            _ => false,
        },
        Key::Tag(x) => match b {
            Key::Tag(y) => expr_eq(x, y),
            _ => false,
        },
    }
}

pub fn cap_eq(a: &Cap, b: &Cap) -> bool {
    expr_eq(&a.e, &b.e) && key_eq(&a.k, &b.k)
}

pub fn read_eq(a: &Read, b: &Read) -> bool {
    expr_eq(&a.e, &b.e) && bytes_eq(&a.a, &b.a)
}

pub fn opt_u8_eq(a: &Option<u8>, b: &Option<u8>) -> bool {
    match a {
        None => match b {
            None => true,
            _ => false,
        },
        Some(x) => match b {
            Some(y) => *x == *y,
            _ => false,
        },
    }
}

pub fn ip_net_eq(a: &IpNet, b: &IpNet) -> bool {
    match a {
        IpNet::V4(x) => match b {
            IpNet::V4(y) => x.addr == y.addr && opt_u8_eq(&x.pre, &y.pre),
            _ => false,
        },
        IpNet::V6(x) => match b {
            IpNet::V6(y) => x.addr == y.addr && opt_u8_eq(&x.pre, &y.pre),
            _ => false,
        },
    }
}

/// `==` on `Lit` (`Bytecode.lean:195`), as `internLit` uses it (`Compiler.lean:67`).
pub fn lit_eq(a: &Lit, b: &Lit) -> bool {
    match a {
        Lit::Str(x) => match b {
            Lit::Str(y) => bytes_eq(x, y),
            _ => false,
        },
        Lit::Uid(x) => match b {
            Lit::Uid(y) => uid_eq(x, y),
            _ => false,
        },
        Lit::Ip(x) => match b {
            Lit::Ip(y) => ip_net_eq(x, y),
            _ => false,
        },
    }
}
