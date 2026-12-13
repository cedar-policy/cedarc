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

//! The combinators of extension calls (`Cedar/Validation/Typechecker.lean:337-389`) and
//! `litStr`, `safeCall` (`CedarcSpec/Exec/Safe.lean:54,42`) on slim results, as in
//! `comb.rs`. `justType` (`Typechecker.lean:337`) is the test of `outs_typed`
//! (`comb_attr.rs`): `rs.mapM justType` succeeds when every result is typed.

use crate::clone::*;
use crate::comb::*;
use crate::comb_attr::*;
use crate::eq::*;
use crate::ext::{datetime, decimal, ipaddr};
use crate::types::*;
use alloc::rc::Rc;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `litStr xs` (`CedarcSpec/Exec/Safe.lean:54`), the typed arguments given by their
/// expressions.
pub fn lit_str(xs: &Vec<Expr>) -> Option<Vec<u8>> {
    if xs.len() != 1 {
        return None;
    }
    match &xs[0] {
        Expr::Lit(Prim::Str(s)) => Some(clone_bytes(s)),
        _ => None,
    }
}

/// `(mk s).isSome` for the parser `mk` that `typeOfCall` (`Typechecker.lean:356`) and
/// `safeCall` use for the constructor `f`; `false` if `f` is not a constructor.
pub fn ctor_accepts(f: &ExtFun, s: &Vec<u8>) -> bool {
    match f {
        ExtFun::Decimal => match decimal::parse(s, 0, s.len()) {
            Some(_) => true,
            None => false,
        },
        ExtFun::Ip => match ipaddr::ip(s, 0, s.len()) {
            Some(_) => true,
            None => false,
        },
        ExtFun::Datetime => match datetime::parse(s, 0, s.len()) {
            Some(_) => true,
            None => false,
        },
        ExtFun::Duration => match datetime::duration_parse(s, 0, s.len()) {
            Some(_) => true,
            None => false,
        },
        _ => false,
    }
}

/// `typeOfConstructor mk xs ty` (`Typechecker.lean:340`), `mk` the parser of `f`: whether it
/// is `ok (ty, ∅)`.
pub fn type_of_constructor(f: &ExtFun, xs: &Vec<Expr>) -> bool {
    if xs.len() != 1 {
        return false;
    }
    match &xs[0] {
        Expr::Lit(Prim::Str(s)) => ctor_accepts(f, s),
        _ => false,
    }
}

/// `safeCall f xs` (`CedarcSpec/Exec/Safe.lean:58`), `xs` given by their expressions.
pub fn safe_call(f: &ExtFun, xs: &Vec<Expr>) -> bool {
    match f {
        ExtFun::Decimal => safe_ctor(f, xs),
        ExtFun::Ip => safe_ctor(f, xs),
        ExtFun::Datetime => safe_ctor(f, xs),
        ExtFun::Duration => safe_ctor(f, xs),
        ExtFun::Offset => false,
        ExtFun::DurationSince => false,
        ExtFun::ToDate => false,
        _ => true,
    }
}

/// `(litStr xs).any fun s => (mk s).isSome`.
pub fn safe_ctor(f: &ExtFun, xs: &Vec<Expr>) -> bool {
    match lit_str(xs) {
        Some(s) => ctor_accepts(f, &s),
        None => false,
    }
}

/// The result `r` is typed `.ext e`.
pub fn ty_ext(r: &Out, e: &ExtType) -> bool {
    match r {
        Out::Typed(s, _, _) => match &s.ty {
            CedarType::Ext(k) => ext_eq(k, e),
            _ => false,
        },
        _ => false,
    }
}

/// `tys.map typeOf = [.ext e]`.
pub fn args1(rs: &Vec<Out>, e: &ExtType) -> bool {
    rs.len() == 1 && ty_ext(&rs[0], e)
}

/// `tys.map typeOf = [.ext e1, .ext e2]`.
pub fn args2(rs: &Vec<Out>, e1: &ExtType, e2: &ExtType) -> bool {
    rs.len() == 2 && ty_ext(&rs[0], e1) && ty_ext(&rs[1], e2)
}

/// `typeOfIsInRange tys xs` (`Typechecker.lean:348`): whether it is `ok`, the arguments
/// `tys` given by `rs`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn type_of_is_in_range(rs: &Vec<Out>) -> bool {
    if rs.len() < 2 {
        return false;
    }
    if !ty_ext(&rs[0], &ExtType::IpAddr) {
        return false;
    }
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 1 <= i, i <= rs.len(),
        decreases rs.len() - i
    ))]
    while i < rs.len() {
        if !ty_ext(&rs[i], &ExtType::IpAddr) {
            return false;
        }
        i += 1;
    }
    true
}

/// `some ty` if `b`.
pub fn ty_if(b: bool, ty: CedarType) -> Option<CedarType> {
    if b { Some(ty) } else { None }
}

/// The type `typeOfCall f tys xs` (`Typechecker.lean:356`) gives the typed arguments `rs`
/// (`tys`), if any.
pub fn call_ty(f: &ExtFun, rs: &Vec<Out>, xs: &Vec<Expr>) -> Option<CedarType> {
    match f {
        ExtFun::Decimal => ty_if(type_of_constructor(f, xs), CedarType::Ext(ExtType::Decimal)),
        ExtFun::Ip => ty_if(type_of_constructor(f, xs), CedarType::Ext(ExtType::IpAddr)),
        ExtFun::Datetime => ty_if(
            type_of_constructor(f, xs),
            CedarType::Ext(ExtType::Datetime),
        ),
        ExtFun::Duration => ty_if(
            type_of_constructor(f, xs),
            CedarType::Ext(ExtType::Duration),
        ),
        ExtFun::LessThan => ty_if(
            args2(rs, &ExtType::Decimal, &ExtType::Decimal),
            CedarType::Bool(BoolType::AnyBool),
        ),
        ExtFun::LessThanOrEqual => ty_if(
            args2(rs, &ExtType::Decimal, &ExtType::Decimal),
            CedarType::Bool(BoolType::AnyBool),
        ),
        ExtFun::GreaterThan => ty_if(
            args2(rs, &ExtType::Decimal, &ExtType::Decimal),
            CedarType::Bool(BoolType::AnyBool),
        ),
        ExtFun::GreaterThanOrEqual => ty_if(
            args2(rs, &ExtType::Decimal, &ExtType::Decimal),
            CedarType::Bool(BoolType::AnyBool),
        ),
        ExtFun::IsIpv4 => ty_if(
            args1(rs, &ExtType::IpAddr),
            CedarType::Bool(BoolType::AnyBool),
        ),
        ExtFun::IsIpv6 => ty_if(
            args1(rs, &ExtType::IpAddr),
            CedarType::Bool(BoolType::AnyBool),
        ),
        ExtFun::IsLoopback => ty_if(
            args1(rs, &ExtType::IpAddr),
            CedarType::Bool(BoolType::AnyBool),
        ),
        ExtFun::IsMulticast => ty_if(
            args1(rs, &ExtType::IpAddr),
            CedarType::Bool(BoolType::AnyBool),
        ),
        ExtFun::IsInRange => ty_if(type_of_is_in_range(rs), CedarType::Bool(BoolType::AnyBool)),
        ExtFun::Offset => ty_if(
            args2(rs, &ExtType::Datetime, &ExtType::Duration),
            CedarType::Ext(ExtType::Datetime),
        ),
        ExtFun::DurationSince => ty_if(
            args2(rs, &ExtType::Datetime, &ExtType::Datetime),
            CedarType::Ext(ExtType::Duration),
        ),
        ExtFun::ToDate => ty_if(
            args1(rs, &ExtType::Datetime),
            CedarType::Ext(ExtType::Datetime),
        ),
        ExtFun::ToTime => ty_if(
            args1(rs, &ExtType::Datetime),
            CedarType::Ext(ExtType::Duration),
        ),
        ExtFun::ToMilliseconds => ty_if(args1(rs, &ExtType::Duration), CedarType::Int),
        ExtFun::ToSeconds => ty_if(args1(rs, &ExtType::Duration), CedarType::Int),
        ExtFun::ToMinutes => ty_if(args1(rs, &ExtType::Duration), CedarType::Int),
        ExtFun::ToHours => ty_if(args1(rs, &ExtType::Duration), CedarType::Int),
        ExtFun::ToDays => ty_if(args1(rs, &ExtType::Duration), CedarType::Int),
    }
}

/// The slim annotation of `.call f xs ty`, the arguments given by `rs` and their
/// expressions `es`.
pub fn call_slim(f: &ExtFun, rs: &Vec<Out>, es: &Vec<Expr>, ty: CedarType) -> Slim {
    let ok = safe_call(f, es);
    Slim {
        ty,
        safe: ok && outs_safe(rs),
        reads: opt_reads(ok, &outs_reads(rs)),
        guards: Vec::new(),
    }
}

/// The result of a call in one environment (the body of `callOut`,
/// `MergedTyping.lean:454`): `rs.mapM justType`, then `typeOfCall f tys xs`
/// (`Cedar/Validation/Typechecker.lean:356`), `xs` the arguments of the substituted call
/// (`elemsE y`). Every `ok` of `typeOfCall` has no capabilities.
pub fn type_of_call(f: &ExtFun, rs: &Vec<Out>, xs: &Vec<Expr>) -> Out {
    if !outs_typed(rs) {
        return Out::Error;
    }
    match call_ty(f, rs, xs) {
        Some(ty) => {
            let es = outs_exprs(rs);
            let s = call_slim(f, rs, &es, ty);
            Out::Typed(Rc::new(s), Expr::Call(clone_ext_fun(f), es), Vec::new())
        }
        None => Out::Error,
    }
}
