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

//! The expression compiler (`CedarcSpec/Exec/Compiler.lean`): the helpers of lines 46-347
//! (literal interning, opcodes, constructor folding, attribute hints, booleans decided by the
//! typing, shared subexpressions, jumping code), `Merged.MTypedExpr.untyped`
//! (`MergedTyping.lean:591`), and the mutual recursion `compileAt`, `condAt`, `bindThen`,
//! `compileNode`, `compileOne` (351-517) with `compileExpr` and `internLitA` (519-528). A
//! Lean `List Instr` is a `Vec<Instr>`; a `Nat` sum that does not fit in a `usize` is
//! `CompileErr::Overflow`. The CSE compares and counts subexpressions on the `MTypedExpr`
//! (`mexpr_eq`, `occ_m`) instead of building their `MTypedExpr.untyped`.

use crate::bytecode::*;
use crate::clone::*;
use crate::eq::*;
use crate::err::CompileErr;
use crate::ext::ipaddr::IpNet;
use crate::ext::{datetime, decimal, ipaddr};
use crate::types::*;
use alloc::rc::Rc;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `Compiler.Ctx` (`Compiler.lean:62`).
pub struct Ctx {
    pub lits: Vec<Lit>,
}

/// One entry of `SCtx` (`Compiler.lean:295`): a shared expression and its depth below the
/// top of the stack.
pub struct Shared {
    pub e: Expr,
    pub depth: usize,
}

/// `Slot` (`Compiler.lean:341`).
pub enum Slot {
    Ins(Instr),
    Jf,
    Jt,
}

/// `a + b` on `Nat`: `Overflow` exactly when the sum does not fit in a `usize`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res is Ok <==> a + b <= usize::MAX,
        res matches Ok(n) ==> n == a + b,
))]
pub fn add_nat(a: usize, b: usize) -> Result<usize, CompileErr> {
    match a.checked_add(b) {
        Some(n) => Ok(n),
        None => Err(CompileErr::Overflow),
    }
}

/// The index of the first literal of `lits` equal to `l` (`findIdx? (· == l)`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn find_lit(lits: &Vec<Lit>, l: &Lit) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= lits.len(),
        decreases lits.len() - i
    ))]
    while i < lits.len() {
        if lit_eq(&lits[i], l) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// `internLit` (`Compiler.lean:66`).
pub fn intern_lit(c: Ctx, l: Lit) -> (Ctx, usize) {
    match find_lit(&c.lits, &l) {
        Some(i) => (c, i),
        None => {
            let n = c.lits.len();
            let mut lits = c.lits;
            lits.push(l);
            (Ctx { lits }, n)
        }
    }
}

/// One instruction.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn one(i: Instr) -> Vec<Instr> {
    let mut v = Vec::new();
    v.push(i);
    v
}

/// `extOpOf` (`Compiler.lean:74`).
pub fn ext_op_of(f: &ExtFun, n: usize) -> Option<Vec<Instr>> {
    match f {
        ExtFun::Offset => Some(one(Instr::Ext(ExtOp::Offset))),
        ExtFun::DurationSince => Some(one(Instr::Ext(ExtOp::DurationSince))),
        ExtFun::LessThan => Some(one(Instr::Ext(ExtOp::DecimalLt))),
        ExtFun::LessThanOrEqual => Some(one(Instr::Ext(ExtOp::DecimalLe))),
        ExtFun::GreaterThan => Some(one(Instr::Ext(ExtOp::DecimalGt))),
        ExtFun::GreaterThanOrEqual => Some(one(Instr::Ext(ExtOp::DecimalGe))),
        ExtFun::ToMilliseconds => Some(one(Instr::Ext(ExtOp::ToMilliseconds))),
        ExtFun::ToSeconds => Some(one(Instr::Ext(ExtOp::ToSeconds))),
        ExtFun::ToMinutes => Some(one(Instr::Ext(ExtOp::ToMinutes))),
        ExtFun::ToHours => Some(one(Instr::Ext(ExtOp::ToHours))),
        ExtFun::ToDays => Some(one(Instr::Ext(ExtOp::ToDays))),
        ExtFun::ToTime => Some(one(Instr::Ext(ExtOp::ToTime))),
        ExtFun::ToDate => Some(one(Instr::Ext(ExtOp::ToDate))),
        ExtFun::IsIpv4 => Some(one(Instr::Ext(ExtOp::IsIpv4))),
        ExtFun::IsIpv6 => Some(one(Instr::Ext(ExtOp::IsIpv6))),
        ExtFun::IsLoopback => Some(one(Instr::Ext(ExtOp::IsLoopback))),
        ExtFun::IsMulticast => Some(one(Instr::Ext(ExtOp::IsMulticast))),
        ExtFun::IsInRange => Some(one(Instr::Ext(ExtOp::IsInRange(n)))),
        ExtFun::Decimal => None,
        ExtFun::Datetime => None,
        ExtFun::Duration => None,
        ExtFun::Ip => None,
    }
}

/// `unaryInstr` (`Compiler.lean:100`).
pub fn unary_instr(op: &UnaryOp) -> Instr {
    match op {
        UnaryOp::Not => Instr::Not,
        UnaryOp::Neg => Instr::Neg,
        UnaryOp::IsEmpty => Instr::IsEmpty,
        UnaryOp::Is(ety) => Instr::IsType(clone_name(ety)),
        UnaryOp::Like(p) => Instr::Like(clone_pattern(p)),
    }
}

/// `binaryInstr` (`Compiler.lean:108`).
pub fn binary_instr(op: &BinaryOp) -> Instr {
    match op {
        BinaryOp::Eq => Instr::Eq,
        BinaryOp::Mem => Instr::Mem,
        BinaryOp::HasTag => Instr::HasTag,
        BinaryOp::GetTag => Instr::GetTag,
        BinaryOp::Less => Instr::Less,
        BinaryOp::LessEq => Instr::LessEq,
        BinaryOp::Add => Instr::Add,
        BinaryOp::Sub => Instr::Sub,
        BinaryOp::Mul => Instr::Mul,
        BinaryOp::Contains => Instr::Contains,
        BinaryOp::ContainsAll => Instr::ContainsAll,
        BinaryOp::ContainsAny => Instr::ContainsAny,
    }
}

/// `foldParsed` (`Compiler.lean:123`).
pub fn fold_parsed(c: Ctx, d: Option<i64>) -> Result<(Ctx, Vec<Instr>), CompileErr> {
    match d {
        Some(d) => Ok((c, one(Instr::PushNum(NumKind::Decimal, d)))),
        None => Err(CompileErr::InvalidDecimal),
    }
}

/// `foldParsedDt` (`Compiler.lean:128`).
pub fn fold_parsed_dt(c: Ctx, dt: Option<i64>) -> Result<(Ctx, Vec<Instr>), CompileErr> {
    match dt {
        Some(dt) => Ok((c, one(Instr::PushNum(NumKind::Datetime, dt)))),
        None => Err(CompileErr::InvalidDatetime),
    }
}

/// `foldParsedDur` (`Compiler.lean:133`).
pub fn fold_parsed_dur(c: Ctx, dur: Option<i64>) -> Result<(Ctx, Vec<Instr>), CompileErr> {
    match dur {
        Some(dur) => Ok((c, one(Instr::PushNum(NumKind::Duration, dur)))),
        None => Err(CompileErr::InvalidDuration),
    }
}

/// `foldParsedIp` (`Compiler.lean:138`).
pub fn fold_parsed_ip(c: Ctx, ip: Option<IpNet>) -> Result<(Ctx, Vec<Instr>), CompileErr> {
    match ip {
        Some(ip) => {
            let (c, r) = intern_lit(c, Lit::Ip(ip));
            Ok((c, one(Instr::PushIp(r))))
        }
        None => Err(CompileErr::InvalidIp),
    }
}

/// The index of the first field of `fs` named `a`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn find_field(fs: &Vec<Field>, a: &Vec<u8>) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= fs.len(),
        decreases fs.len() - i
    ))]
    while i < fs.len() {
        if bytes_eq(&fs[i].attr, a) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// `hintOfType` (`Compiler.lean:172`).
pub fn hint_of_type(a: &Vec<u8>, ty: &CedarType) -> AttrHint {
    match ty {
        CedarType::Record(fs) => match find_field(fs, a) {
            Some(i) => AttrHint::Pos(i),
            None => AttrHint::None,
        },
        CedarType::Entity(ety) => AttrHint::Ety(clone_name(ety)),
        _ => AttrHint::None,
    }
}

/// `MTypedExpr.anns` (`MergedTyping.lean:272`).
pub fn anns<'a>(m: &'a MTypedExpr) -> &'a Vec<Ann> {
    match m {
        MTypedExpr::Lit(_, a) => a,
        MTypedExpr::Var(_, a) => a,
        MTypedExpr::Ite(_, _, _, a) => a,
        MTypedExpr::And(_, _, a) => a,
        MTypedExpr::Or(_, _, a) => a,
        MTypedExpr::UnaryApp(_, _, a) => a,
        MTypedExpr::BinaryApp(_, _, _, a) => a,
        MTypedExpr::GetAttr(_, _, a) => a,
        MTypedExpr::HasAttr(_, _, a) => a,
        MTypedExpr::ExtHasAttr(_, _, _, a) => a,
        MTypedExpr::Set(_, a) => a,
        MTypedExpr::Record(_, a) => a,
        MTypedExpr::Call(_, _, a) => a,
    }
}

/// `attrHint` (`Compiler.lean:182`): the hint from the type of the first typed annotation.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn attr_hint(e: &MTypedExpr, a: &Vec<u8>) -> AttrHint {
    let xs = anns(e);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        match &xs[i] {
            Ann::Typed(s) => {
                return hint_of_type(a, &s.ty);
            }
            _ => {}
        }
        i += 1;
    }
    AttrHint::None
}

/// `MTypedExpr.deadEverywhere` (`MergedTyping.lean:278`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn dead_everywhere(m: &MTypedExpr) -> bool {
    let xs = anns(m);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        match &xs[i] {
            Ann::Dead => {}
            _ => {
                return false;
            }
        }
        i += 1;
    }
    true
}

/// `annIs` (`Compiler.lean:201`).
pub fn ann_is(b: bool, a: &Ann) -> bool {
    match a {
        Ann::Dead => true,
        Ann::Typed(s) => {
            s.safe
                && match &s.ty {
                    CedarType::Bool(BoolType::TT) => b,
                    CedarType::Bool(BoolType::FF) => !b,
                    _ => false,
                }
        }
        Ann::Error => false,
    }
}

/// `xs.all (annIs b)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn all_ann_is(b: bool, xs: &Vec<Ann>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        if !ann_is(b, &xs[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// `foldB` (`Compiler.lean:213`).
pub fn fold_b(m: &MTypedExpr) -> Option<bool> {
    if all_ann_is(true, anns(m)) {
        Some(true)
    } else if all_ann_is(false, anns(m)) {
        Some(false)
    } else {
        None
    }
}

/// `Merged.MTypedExpr.untyped` (`MergedTyping.lean:584`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases m))]
pub fn untyped(m: &MTypedExpr) -> Expr {
    match m {
        MTypedExpr::Lit(p, _) => Expr::Lit(clone_prim(p)),
        MTypedExpr::Var(v, _) => Expr::Var(clone_var(v)),
        MTypedExpr::Ite(a, b, c, _) => Expr::Ite(
            Rc::new(untyped(a)),
            Rc::new(untyped(b)),
            Rc::new(untyped(c)),
        ),
        MTypedExpr::And(a, b, _) => Expr::And(Rc::new(untyped(a)), Rc::new(untyped(b))),
        MTypedExpr::Or(a, b, _) => Expr::Or(Rc::new(untyped(a)), Rc::new(untyped(b))),
        MTypedExpr::UnaryApp(op, e, _) => Expr::UnaryApp(clone_unary_op(op), Rc::new(untyped(e))),
        MTypedExpr::BinaryApp(op, a, b, _) => Expr::BinaryApp(
            clone_binary_op(op),
            Rc::new(untyped(a)),
            Rc::new(untyped(b)),
        ),
        MTypedExpr::GetAttr(e, a, _) => Expr::GetAttr(Rc::new(untyped(e)), clone_bytes(a)),
        MTypedExpr::HasAttr(e, a, _) => Expr::HasAttr(Rc::new(untyped(e)), clone_bytes(a)),
        MTypedExpr::ExtHasAttr(e, a, l, _) => {
            Expr::ExtHasAttr(Rc::new(untyped(e)), clone_bytes(a), clone_path(l))
        }
        MTypedExpr::Set(xs, _) => Expr::Set(untyped_list(xs)),
        MTypedExpr::Record(axs, _) => Expr::Record(untyped_rec(axs)),
        MTypedExpr::Call(f, xs, _) => Expr::Call(clone_ext_fun(f), untyped_list(xs)),
    }
}

/// `Merged.MTypedExpr.untypedList` (`MergedTyping.lean:599`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases xs))]
pub fn untyped_list(xs: &Vec<MTypedExpr>) -> Vec<Expr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        proof! { assert(decreases_to!(xs => xs[i as int])); }
        out.push(untyped(&xs[i]));
        i += 1;
    }
    out
}

/// `Merged.MTypedExpr.untypedRec` (`MergedTyping.lean:603`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases axs))]
pub fn untyped_rec(axs: &Vec<(Vec<u8>, MTypedExpr)>) -> Vec<(Vec<u8>, Expr)> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= axs.len(),
        decreases axs.len() - i
    ))]
    while i < axs.len() {
        let p = &axs[i];
        proof! { assert(decreases_to!(axs => axs[i as int])); }
        out.push((clone_bytes(&p.0), untyped(&p.1)));
        i += 1;
    }
    out
}

/// `if x == e then 1 else 0`.
pub fn occ_self(e: &Expr, x: &Expr) -> usize {
    if expr_eq(x, e) { 1 } else { 0 }
}

/// `occE` (`Compiler.lean:231`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases expr_size(*x), 0int))]
pub fn occ_e(e: &Expr, x: &Expr) -> Result<usize, CompileErr> {
    let n = occ_self(e, x);
    match x {
        Expr::Lit(_) => Ok(n),
        Expr::Var(_) => Ok(n),
        Expr::Ite(a, b, c) => match occ_e2(e, n, a, b) {
            Ok(k) => occ_e1(e, k, c),
            Err(r) => Err(r),
        },
        Expr::And(a, b) => occ_e2(e, n, a, b),
        Expr::Or(a, b) => occ_e2(e, n, a, b),
        Expr::BinaryApp(_, a, b) => occ_e2(e, n, a, b),
        Expr::UnaryApp(_, a) => occ_e1(e, n, a),
        Expr::GetAttr(a, _) => occ_e1(e, n, a),
        Expr::HasAttr(a, _) => occ_e1(e, n, a),
        Expr::ExtHasAttr(a, _, _) => occ_e1(e, n, a),
        Expr::Set(xs) => match occ_e_list(e, xs) {
            Ok(k) => add_nat(n, k),
            Err(r) => Err(r),
        },
        Expr::Call(_, xs) => match occ_e_list(e, xs) {
            Ok(k) => add_nat(n, k),
            Err(r) => Err(r),
        },
        Expr::Record(axs) => match occ_e_rec(e, axs) {
            Ok(k) => add_nat(n, k),
            Err(r) => Err(r),
        },
    }
}

/// `n + occE e a`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases expr_size(*a), 1int))]
pub fn occ_e1(e: &Expr, n: usize, a: &Expr) -> Result<usize, CompileErr> {
    match occ_e(e, a) {
        Ok(k) => add_nat(n, k),
        Err(r) => Err(r),
    }
}

/// `n + occE e a + occE e b`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases expr_size(*a) + expr_size(*b), 2int))]
pub fn occ_e2(e: &Expr, n: usize, a: &Expr, b: &Expr) -> Result<usize, CompileErr> {
    match occ_e1(e, n, a) {
        Ok(k) => occ_e1(e, k, b),
        Err(r) => Err(r),
    }
}

/// `occEList` (`Compiler.lean:241`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases exprs_size(xs@), 2int))]
pub fn occ_e_list(e: &Expr, xs: &Vec<Expr>) -> Result<usize, CompileErr> {
    let mut n = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        proof! { lemma_exprs_size_index(xs@, i as int); }
        match occ_e1(e, n, &xs[i]) {
            Ok(k) => n = k,
            Err(r) => return Err(r),
        }
        i += 1;
    }
    Ok(n)
}

/// `occERec` (`Compiler.lean:245`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases rec_size(axs@), 2int))]
pub fn occ_e_rec(e: &Expr, axs: &Vec<(Vec<u8>, Expr)>) -> Result<usize, CompileErr> {
    let mut n = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= axs.len(),
        decreases axs.len() - i
    ))]
    while i < axs.len() {
        proof! { lemma_rec_size_index(axs@, i as int); }
        match occ_e1(e, n, &axs[i].1) {
            Ok(k) => n = k,
            Err(r) => return Err(r),
        }
        i += 1;
    }
    Ok(n)
}

/// `MTypedExpr.untyped a == MTypedExpr.untyped b`: `expr_eq` on two `MTypedExpr`s, the annotations ignored.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases a))]
pub fn mexpr_eq(a: &MTypedExpr, b: &MTypedExpr) -> bool {
    match a {
        MTypedExpr::Lit(p, _) => match b {
            MTypedExpr::Lit(q, _) => prim_eq(p, q),
            _ => false,
        },
        MTypedExpr::Var(v, _) => match b {
            MTypedExpr::Var(w, _) => var_eq(v, w),
            _ => false,
        },
        MTypedExpr::Ite(a1, a2, a3, _) => match b {
            MTypedExpr::Ite(b1, b2, b3, _) => {
                mexpr_eq(a1, b1) && mexpr_eq(a2, b2) && mexpr_eq(a3, b3)
            }
            _ => false,
        },
        MTypedExpr::And(a1, a2, _) => match b {
            MTypedExpr::And(b1, b2, _) => mexpr_eq(a1, b1) && mexpr_eq(a2, b2),
            _ => false,
        },
        MTypedExpr::Or(a1, a2, _) => match b {
            MTypedExpr::Or(b1, b2, _) => mexpr_eq(a1, b1) && mexpr_eq(a2, b2),
            _ => false,
        },
        MTypedExpr::UnaryApp(o, a1, _) => match b {
            MTypedExpr::UnaryApp(p, b1, _) => unary_op_eq(o, p) && mexpr_eq(a1, b1),
            _ => false,
        },
        MTypedExpr::BinaryApp(o, a1, a2, _) => match b {
            MTypedExpr::BinaryApp(p, b1, b2, _) => {
                binary_op_eq(o, p) && mexpr_eq(a1, b1) && mexpr_eq(a2, b2)
            }
            _ => false,
        },
        MTypedExpr::GetAttr(a1, s, _) => match b {
            MTypedExpr::GetAttr(b1, t, _) => mexpr_eq(a1, b1) && bytes_eq(s, t),
            _ => false,
        },
        MTypedExpr::HasAttr(a1, s, _) => match b {
            MTypedExpr::HasAttr(b1, t, _) => mexpr_eq(a1, b1) && bytes_eq(s, t),
            _ => false,
        },
        MTypedExpr::ExtHasAttr(a1, s, l, _) => match b {
            MTypedExpr::ExtHasAttr(b1, t, m, _) => {
                mexpr_eq(a1, b1) && bytes_eq(s, t) && path_eq(l, m)
            }
            _ => false,
        },
        MTypedExpr::Set(xs, _) => match b {
            MTypedExpr::Set(ys, _) => mexprs_eq(xs, ys),
            _ => false,
        },
        MTypedExpr::Record(xs, _) => match b {
            MTypedExpr::Record(ys, _) => attr_mexprs_eq(xs, ys),
            _ => false,
        },
        MTypedExpr::Call(f, xs, _) => match b {
            MTypedExpr::Call(g, ys, _) => ext_fun_eq(f, g) && mexprs_eq(xs, ys),
            _ => false,
        },
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(decreases a))]
pub fn mexprs_eq(a: &Vec<MTypedExpr>, b: &Vec<MTypedExpr>) -> bool {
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
        if !mexpr_eq(&a[i], &b[i]) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(decreases p))]
pub fn attr_mexpr_eq(p: &(Vec<u8>, MTypedExpr), q: &(Vec<u8>, MTypedExpr)) -> bool {
    bytes_eq(&p.0, &q.0) && mexpr_eq(&p.1, &q.1)
}

#[cfg_attr(verus_keep_ghost, verus_spec(decreases a))]
pub fn attr_mexprs_eq(a: &Vec<(Vec<u8>, MTypedExpr)>, b: &Vec<(Vec<u8>, MTypedExpr)>) -> bool {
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
        if !attr_mexpr_eq(&a[i], &b[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// `occE (MTypedExpr.untyped s) (MTypedExpr.untyped x)`, without building either expression.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases x, 0int))]
pub fn occ_m(s: &MTypedExpr, x: &MTypedExpr) -> Result<usize, CompileErr> {
    let n = if mexpr_eq(x, s) { 1 } else { 0 };
    match x {
        MTypedExpr::Lit(_, _) => Ok(n),
        MTypedExpr::Var(_, _) => Ok(n),
        MTypedExpr::Ite(a, b, c, _) => match occ_m1(s, n, a) {
            Ok(k) => match occ_m1(s, k, b) {
                Ok(k) => occ_m1(s, k, c),
                Err(r) => Err(r),
            },
            Err(r) => Err(r),
        },
        MTypedExpr::And(a, b, _) => match occ_m1(s, n, a) {
            Ok(k) => occ_m1(s, k, b),
            Err(r) => Err(r),
        },
        MTypedExpr::Or(a, b, _) => match occ_m1(s, n, a) {
            Ok(k) => occ_m1(s, k, b),
            Err(r) => Err(r),
        },
        MTypedExpr::BinaryApp(_, a, b, _) => match occ_m1(s, n, a) {
            Ok(k) => occ_m1(s, k, b),
            Err(r) => Err(r),
        },
        MTypedExpr::UnaryApp(_, a, _) => occ_m1(s, n, a),
        MTypedExpr::GetAttr(a, _, _) => occ_m1(s, n, a),
        MTypedExpr::HasAttr(a, _, _) => occ_m1(s, n, a),
        MTypedExpr::ExtHasAttr(a, _, _, _) => occ_m1(s, n, a),
        MTypedExpr::Set(xs, _) => match occ_m_list(s, xs) {
            Ok(k) => add_nat(n, k),
            Err(r) => Err(r),
        },
        MTypedExpr::Call(_, xs, _) => match occ_m_list(s, xs) {
            Ok(k) => add_nat(n, k),
            Err(r) => Err(r),
        },
        MTypedExpr::Record(axs, _) => match occ_m_rec(s, axs) {
            Ok(k) => add_nat(n, k),
            Err(r) => Err(r),
        },
    }
}

/// `n + occ_m(s, a)`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases a, 1int))]
pub fn occ_m1(s: &MTypedExpr, n: usize, a: &MTypedExpr) -> Result<usize, CompileErr> {
    match occ_m(s, a) {
        Ok(k) => add_nat(n, k),
        Err(r) => Err(r),
    }
}

/// `occEList (MTypedExpr.untyped s) (MTypedExpr.untypedList xs)`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases xs, 1int))]
pub fn occ_m_list(s: &MTypedExpr, xs: &Vec<MTypedExpr>) -> Result<usize, CompileErr> {
    let mut n = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        proof! { assert(decreases_to!(xs => xs[i as int])); }
        match occ_m1(s, n, &xs[i]) {
            Ok(k) => n = k,
            Err(r) => return Err(r),
        }
        i += 1;
    }
    Ok(n)
}

/// `occERec (MTypedExpr.untyped s) (MTypedExpr.untypedRec axs)`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases axs, 1int))]
pub fn occ_m_rec(s: &MTypedExpr, axs: &Vec<(Vec<u8>, MTypedExpr)>) -> Result<usize, CompileErr> {
    let mut n = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= axs.len(),
        decreases axs.len() - i
    ))]
    while i < axs.len() {
        proof! { assert(decreases_to!(axs => axs[i as int].1)); }
        match occ_m1(s, n, &axs[i].1) {
            Ok(k) => n = k,
            Err(r) => return Err(r),
        }
        i += 1;
    }
    Ok(n)
}

/// The first child of `m` on its leftmost path, if any (the head of `leftPath m`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(a) ==> decreases_to!(*m => *a)
))]
pub fn left_child<'a>(m: &'a MTypedExpr) -> Option<&'a MTypedExpr> {
    match m {
        MTypedExpr::Ite(a, _, _, _) => Some(a),
        MTypedExpr::And(a, _, _) => Some(a),
        MTypedExpr::Or(a, _, _) => Some(a),
        MTypedExpr::UnaryApp(_, a, _) => Some(a),
        MTypedExpr::BinaryApp(_, a, _, _) => Some(a),
        MTypedExpr::GetAttr(a, _, _) => Some(a),
        MTypedExpr::HasAttr(a, _, _) => Some(a),
        MTypedExpr::ExtHasAttr(a, _, _, _) => Some(a),
        MTypedExpr::Set(xs, _) => {
            if xs.len() > 0 {
                Some(&xs[0])
            } else {
                None
            }
        }
        MTypedExpr::Call(_, xs, _) => {
            if xs.len() > 0 {
                Some(&xs[0])
            } else {
                None
            }
        }
        MTypedExpr::Record(axs, _) => {
            if axs.len() > 0 {
                Some(&axs[0].1)
            } else {
                None
            }
        }
        MTypedExpr::Lit(_, _) => None,
        MTypedExpr::Var(_, _) => None,
    }
}

/// The length of `leftPath m` (`Compiler.lean:251`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases m))]
pub fn left_path_len(m: &MTypedExpr) -> Result<usize, CompileErr> {
    match left_child(m) {
        None => Ok(0),
        Some(a) => match left_path_len(a) {
            Ok(n) => add_nat(n, 1),
            Err(r) => Err(r),
        },
    }
}

/// `(leftPath m)[k]?`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(s) ==> decreases_to!(*m => *s)
    decreases m
))]
pub fn left_at<'a>(m: &'a MTypedExpr, k: usize) -> Option<&'a MTypedExpr> {
    match left_child(m) {
        None => None,
        Some(a) => {
            if k == 0 {
                Some(a)
            } else {
                left_at(a, k - 1)
            }
        }
    }
}

/// `worth` (`Compiler.lean:272`).
pub fn worth(m: &MTypedExpr) -> bool {
    match m {
        MTypedExpr::Lit(_, _) => false,
        MTypedExpr::Var(_, _) => false,
        MTypedExpr::And(_, _, _) => false,
        MTypedExpr::Or(_, _, _) => false,
        MTypedExpr::Ite(_, _, _, _) => false,
        _ => true,
    }
}

/// `foldB m == some b`.
pub fn fold_b_is(m: &MTypedExpr, b: bool) -> bool {
    match fold_b(m) {
        Some(x) => x == b,
        None => false,
    }
}

/// `isTrue` (`Compiler.lean:284`).
pub fn is_true(m: &MTypedExpr) -> bool {
    match m {
        MTypedExpr::Lit(Prim::Bool(true), _) => true,
        _ => fold_b_is(m, true),
    }
}

/// `isFalse` (`Compiler.lean:290`).
pub fn is_false(m: &MTypedExpr) -> bool {
    match m {
        MTypedExpr::Lit(Prim::Bool(false), _) => true,
        _ => fold_b_is(m, false),
    }
}

/// `shift` (`Compiler.lean:298`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn shift(ctx: &Vec<Shared>) -> Result<Vec<Shared>, CompileErr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ctx.len(),
        decreases ctx.len() - i
    ))]
    while i < ctx.len() {
        let p = &ctx[i];
        match add_nat(p.depth, 1) {
            Ok(d) => out.push(Shared {
                e: clone_expr(&p.e),
                depth: d,
            }),
            Err(r) => return Err(r),
        }
        i += 1;
    }
    Ok(out)
}

/// `lookupS` (`Compiler.lean:301`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn lookup_s(ctx: &Vec<Shared>, x: &Expr) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ctx.len(),
        decreases ctx.len() - i
    ))]
    while i < ctx.len() {
        if expr_eq(&ctx[i].e, x) {
            return Some(ctx[i].depth);
        }
        i += 1;
    }
    None
}

/// `lookupM` (`Compiler.lean:317`).
pub fn lookup_m(ctx: &Vec<Shared>, m: &MTypedExpr) -> Option<usize> {
    if ctx.len() == 0 {
        None
    } else {
        lookup_s(ctx, &untyped(m))
    }
}

/// The length of `(leftPath m).takeWhile fun s => (lookupS ctx (MTypedExpr.untyped s)).isNone`, `n`
/// the length of `leftPath m`.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r <= n))]
pub fn unshared_len(ctx: &Vec<Shared>, m: &MTypedExpr, n: usize) -> usize {
    if ctx.len() == 0 {
        return n;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n,
        decreases n - i
    ))]
    while i < n {
        match left_at(m, i) {
            Some(s) => match lookup_s(ctx, &untyped(s)) {
                Some(_) => {
                    return i;
                }
                None => {}
            },
            None => {}
        }
        i += 1;
    }
    n
}

/// The test of the `filter` of `cands`: `worth s && !s.deadEverywhere && (foldB s).isNone &&
/// 2 ≤ occE (MTypedExpr.untyped s) (MTypedExpr.untyped m)`.
pub fn cand(s: &MTypedExpr, m: &MTypedExpr) -> Result<bool, CompileErr> {
    if worth(s) && !dead_everywhere(s) && fold_b(s).is_none() {
        match occ_m(s, m) {
            Ok(k) => Ok(2 <= k),
            Err(r) => Err(r),
        }
    } else {
        Ok(false)
    }
}

/// `cands` (`Compiler.lean:309`): the candidates, deepest first, as their indices in
/// `leftPath m`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn cands(ctx: &Vec<Shared>, m: &MTypedExpr) -> Result<Vec<usize>, CompileErr> {
    let n = match left_path_len(m) {
        Ok(n) => n,
        Err(r) => return Err(r),
    };
    let k = unshared_len(ctx, m, n);
    let mut kept = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= k,
        decreases k - i
    ))]
    while i < k {
        match left_at(m, i) {
            Some(s) => match cand(s, m) {
                Ok(true) => kept.push(i),
                Ok(false) => {}
                Err(r) => return Err(r),
            },
            None => {}
        }
        i += 1;
    }
    Ok(rev_idx(&kept))
}

/// `cands`, `em` being `MTypedExpr.untyped m` (not read).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn cands_e(ctx: &Vec<Shared>, m: &MTypedExpr, _em: &Expr) -> Result<Vec<usize>, CompileErr> {
    cands(ctx, m)
}

/// `xs.reverse`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rev_idx(xs: &Vec<usize>) -> Vec<usize> {
    let mut out = Vec::new();
    let mut j = xs.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= xs.len(),
        decreases j
    ))]
    while j > 0 {
        j -= 1;
        out.push(xs[j]);
    }
    out
}

/// `fill` (`Compiler.lean:349`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn fill(l: usize, xs: &Vec<Slot>) -> Vec<Instr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        match &xs[i] {
            Slot::Ins(x) => out.push(clone_instr(x)),
            Slot::Jf => out.push(Instr::JmpIfFalse(l)),
            Slot::Jt => out.push(Instr::JmpIfTrue(l)),
        }
        i += 1;
    }
    out
}

/// The `match` of `splits`: neither side of a `&&` is `isTrue`, neither side of a `||`
/// is `isFalse`.
pub fn splits_shape(m: &MTypedExpr) -> bool {
    match m {
        MTypedExpr::And(a, b, _) => !is_true(a) && !is_true(b),
        MTypedExpr::Or(a, b, _) => !is_false(a) && !is_false(b),
        _ => false,
    }
}

/// `splits` (`Compiler.lean:358`).
pub fn splits(ctx: &Vec<Shared>, m: &MTypedExpr) -> Result<bool, CompileErr> {
    if !dead_everywhere(m) && fold_b(m).is_none() {
        if lookup_m(ctx, m).is_none() {
            match cands(ctx, m) {
                Ok(cs) => Ok(cs.len() == 0 && splits_shape(m)),
                Err(r) => Err(r),
            }
        } else {
            Ok(false)
        }
    } else {
        Ok(false)
    }
}

/// The state of `compileOne` (`Compiler.lean:521`), `Nat × Ctx × SCtx`: the index of the
/// next instruction, the literal table and the shared values.
pub struct St {
    pub base: usize,
    pub c: Ctx,
    pub ctx: Vec<Shared>,
}

/// `out ++ xs`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn push_instrs(mut out: Vec<Instr>, mut xs: Vec<Instr>) -> Vec<Instr> {
    out.append(&mut xs);
    out
}

/// `out ++ [i]`.
pub fn push_instr(mut out: Vec<Instr>, i: Instr) -> Vec<Instr> {
    out.push(i);
    out
}

/// `out.set p i`: overwrites the placeholder at `p`. `p` is always the length of `out` before
/// a push, so the `Err` branch is not taken.
pub fn set_instr(mut out: Vec<Instr>, p: usize, i: Instr) -> Result<Vec<Instr>, CompileErr> {
    if p < out.len() {
        let mut x = i;
        core::mem::swap(&mut out[p], &mut x);
        Ok(out)
    } else {
        Err(CompileErr::Overflow)
    }
}

/// A copy of a `Slot`.
pub fn clone_slot(s: &Slot) -> Slot {
    match s {
        Slot::Ins(i) => Slot::Ins(clone_instr(i)),
        Slot::Jf => Slot::Jf,
        Slot::Jt => Slot::Jt,
    }
}

/// `out ++ xs`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn push_slots(mut out: Vec<Slot>, xs: &Vec<Slot>) -> Vec<Slot> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        out.push(clone_slot(&xs[i]));
        i += 1;
    }
    out
}

/// `xs.map .ins`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn ins_slots(xs: &Vec<Instr>) -> Vec<Slot> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        out.push(Slot::Ins(clone_instr(&xs[i])));
        i += 1;
    }
    out
}

/// `if on then .jt else .jf`.
pub fn jump_slot(on: bool) -> Slot {
    if on { Slot::Jt } else { Slot::Jf }
}

/// `mi.map .ins ++ [if on then .jt else .jf]`: the jumping code of a node compiled as a value.
pub fn value_slots(mi: &Vec<Instr>, on: bool) -> Vec<Slot> {
    let mut out = ins_slots(mi);
    out.push(jump_slot(on));
    out
}

/// The jumping code of a `&&` that `splits`: `ai` jumps on `false`, past the code (to `l`)
/// when `on`.
pub fn and_slots(on: bool, l: usize, ai: Vec<Slot>, bi: &Vec<Slot>) -> Vec<Slot> {
    if on {
        push_slots(ins_slots(&fill(l, &ai)), bi)
    } else {
        push_slots(ai, bi)
    }
}

/// The jumping code of a `||` that `splits`: `ai` jumps on `true`, past the code (to `l`)
/// when `!on`.
pub fn or_slots(on: bool, l: usize, ai: Vec<Slot>, bi: &Vec<Slot>) -> Vec<Slot> {
    if on {
        push_slots(ai, bi)
    } else {
        push_slots(ins_slots(&fill(l, &ai)), bi)
    }
}

/// `(e, 0) :: shift ctx`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn bind_ctx(e: Expr, ctx: &Vec<Shared>) -> Result<Vec<Shared>, CompileErr> {
    let mut out = Vec::new();
    out.push(Shared { e, depth: 0 });
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ctx.len(),
        decreases ctx.len() - i
    ))]
    while i < ctx.len() {
        let p = &ctx[i];
        match add_nat(p.depth, 1) {
            Ok(d) => out.push(Shared {
                e: clone_expr(&p.e),
                depth: d,
            }),
            Err(r) => return Err(r),
        }
        i += 1;
    }
    Ok(out)
}

/// A copy of an `SCtx`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn clone_sctx(ctx: &Vec<Shared>) -> Vec<Shared> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ctx.len(),
        decreases ctx.len() - i
    ))]
    while i < ctx.len() {
        out.push(Shared {
            e: clone_expr(&ctx[i].e),
            depth: ctx[i].depth,
        });
        i += 1;
    }
    out
}

/// `axs.map Prod.fst`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rec_keys(axs: &Vec<(Vec<u8>, MTypedExpr)>) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= axs.len(),
        decreases axs.len() - i
    ))]
    while i < axs.len() {
        out.push(clone_bytes(&axs[i].0));
        i += 1;
    }
    out
}

/// The string of the argument list `[.lit (.string s) _]`.
pub fn ctor_arg(args: &Vec<MTypedExpr>) -> Option<&Vec<u8>> {
    if args.len() == 1 {
        match &args[0] {
            MTypedExpr::Lit(Prim::Str(s), _) => Some(s),
            _ => None,
        }
    } else {
        None
    }
}

/// The constructor cases of `compileNode`'s `.call` (`Compiler.lean:491-502`), `s` the
/// literal string argument.
pub fn fold_ctor(c: Ctx, f: &ExtFun, s: &Vec<u8>) -> Result<(Ctx, Vec<Instr>), CompileErr> {
    match f {
        ExtFun::Decimal => fold_parsed(c, decimal::parse(s, 0, s.len())),
        ExtFun::Datetime => fold_parsed_dt(c, datetime::parse(s, 0, s.len())),
        ExtFun::Duration => fold_parsed_dur(c, datetime::duration_parse(s, 0, s.len())),
        ExtFun::Ip => fold_parsed_ip(c, ipaddr::ip(s, 0, s.len())),
        _ => Err(CompileErr::CtorNeedsLiteral),
    }
}

/// `compileAt` (`Compiler.lean:367`) from `off + out.len()`, appended to `out`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases m, 2int, 0int))]
pub fn compile_at_acc(
    c: Ctx,
    off: usize,
    m: &MTypedExpr,
    ctx: &Vec<Shared>,
    out: Vec<Instr>,
) -> Result<(Ctx, Vec<Instr>), CompileErr> {
    if dead_everywhere(m) {
        Ok((c, push_instr(out, Instr::Raise(Error::TypeError))))
    } else {
        match fold_b(m) {
            Some(b) => Ok((c, push_instr(out, Instr::PushBool(b)))),
            None => match lookup_m(ctx, m) {
                Some(k) => Ok((c, push_instr(out, Instr::Dup(k)))),
                None => match cands(ctx, m) {
                    Ok(cs) => bind_then_acc(c, off, m, ctx, &cs, 0, out),
                    Err(r) => Err(r),
                },
            },
        }
    }
}

/// `compileAt` (`Compiler.lean:367`).
pub fn compile_at(
    c: Ctx,
    base: usize,
    m: &MTypedExpr,
    ctx: &Vec<Shared>,
) -> Result<(Ctx, Vec<Instr>), CompileErr> {
    compile_at_acc(c, base, m, ctx, Vec::new())
}

/// `condAt` (`Compiler.lean:385`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases m, 4int, 0int))]
pub fn cond_at(
    c: Ctx,
    base: usize,
    m: &MTypedExpr,
    ctx: &Vec<Shared>,
    on: bool,
) -> Result<(Ctx, Vec<Slot>), CompileErr> {
    match m {
        MTypedExpr::And(a, b, _) => match splits(ctx, m) {
            Ok(true) => match cond_at(c, base, a, ctx, false) {
                Ok((c, ai)) => match add_nat(base, ai.len()) {
                    Ok(b1) => match cond_at(c, b1, b, ctx, on) {
                        Ok((c, bi)) => match add_nat(b1, bi.len()) {
                            Ok(l) => Ok((c, and_slots(on, l, ai, &bi))),
                            Err(r) => Err(r),
                        },
                        Err(r) => Err(r),
                    },
                    Err(r) => Err(r),
                },
                Err(r) => Err(r),
            },
            Ok(false) => match compile_at_acc(c, base, m, ctx, Vec::new()) {
                Ok((c, mi)) => Ok((c, value_slots(&mi, on))),
                Err(r) => Err(r),
            },
            Err(r) => Err(r),
        },
        MTypedExpr::Or(a, b, _) => match splits(ctx, m) {
            Ok(true) => match cond_at(c, base, a, ctx, true) {
                Ok((c, ai)) => match add_nat(base, ai.len()) {
                    Ok(b1) => match cond_at(c, b1, b, ctx, on) {
                        Ok((c, bi)) => match add_nat(b1, bi.len()) {
                            Ok(l) => Ok((c, or_slots(on, l, ai, &bi))),
                            Err(r) => Err(r),
                        },
                        Err(r) => Err(r),
                    },
                    Err(r) => Err(r),
                },
                Err(r) => Err(r),
            },
            Ok(false) => match compile_at_acc(c, base, m, ctx, Vec::new()) {
                Ok((c, mi)) => Ok((c, value_slots(&mi, on))),
                Err(r) => Err(r),
            },
            Err(r) => Err(r),
        },
        _ => match compile_at_acc(c, base, m, ctx, Vec::new()) {
            Ok((c, mi)) => Ok((c, value_slots(&mi, on))),
            Err(r) => Err(r),
        },
    }
}

/// `bindThen c (off + out.len()) m ctx (cs[j..])` (`Compiler.lean:416`) appended to `out`, the
/// candidates `cs` given by their indices in `leftPath m` (`cands`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases m, 1int, cs.len() - j))]
pub fn bind_then_acc(
    c: Ctx,
    off: usize,
    m: &MTypedExpr,
    ctx: &Vec<Shared>,
    cs: &Vec<usize>,
    j: usize,
    out: Vec<Instr>,
) -> Result<(Ctx, Vec<Instr>), CompileErr> {
    if j < cs.len() {
        match left_at(m, cs[j]) {
            Some(s) => match compile_at_acc(c, off, s, ctx, out) {
                Ok((c, out)) => match bind_ctx(untyped(s), ctx) {
                    Ok(ctx1) => match bind_then_acc(c, off, m, &ctx1, cs, j + 1, out) {
                        Ok((c, out)) => Ok((c, push_instr(out, Instr::Nip))),
                        Err(r) => Err(r),
                    },
                    Err(r) => Err(r),
                },
                Err(r) => Err(r),
            },
            None => Err(CompileErr::NoNode),
        }
    } else {
        compile_node_acc(c, off, m, ctx, out)
    }
}

/// `bindThen c base m ctx (cs[j..])` (`Compiler.lean:416`).
pub fn bind_then(
    c: Ctx,
    base: usize,
    m: &MTypedExpr,
    ctx: &Vec<Shared>,
    cs: &Vec<usize>,
    j: usize,
) -> Result<(Ctx, Vec<Instr>), CompileErr> {
    bind_then_acc(c, base, m, ctx, cs, j, Vec::new())
}

/// Sets the holes of the jumping code `xs`, pushed at `p` as `fill 0 xs`, to `l`: `out` is
/// then `A ++ fill l xs ++ B`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn patch_holes(
    out: Vec<Instr>,
    p: usize,
    l: usize,
    xs: &Vec<Slot>,
) -> Result<Vec<Instr>, CompileErr> {
    let mut out = out;
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= xs.len(),
        decreases xs.len() - k
    ))]
    while k < xs.len() {
        let x = match &xs[k] {
            Slot::Ins(_) => None,
            Slot::Jf => Some(Instr::JmpIfFalse(l)),
            Slot::Jt => Some(Instr::JmpIfTrue(l)),
        };
        match x {
            Some(i) => match add_nat(p, k) {
                Ok(pk) => match set_instr(out, pk, i) {
                    Ok(o) => out = o,
                    Err(r) => return Err(r),
                },
                Err(r) => return Err(r),
            },
            None => {}
        }
        k += 1;
    }
    Ok(out)
}

/// `fill l ai ++ bi ++ [.jmp lend] ++ [.pushBool v]`, the code of a `&&` (`v = false`) or a
/// `||` (`v = true`), once `bi` is in `out`: `ai` was pushed at `p` as `fill 0 ai`.
pub fn short_end(
    out: Vec<Instr>,
    off: usize,
    p: usize,
    ai: &Vec<Slot>,
    v: bool,
) -> Result<Vec<Instr>, CompileErr> {
    match add_nat(off, out.len()) {
        Ok(a1) => match add_nat(a1, 1) {
            Ok(l) => match add_nat(l, 1) {
                Ok(lend) => match patch_holes(out, p, l, ai) {
                    Ok(out) => Ok(push_instr(
                        push_instr(out, Instr::Jmp(lend)),
                        Instr::PushBool(v),
                    )),
                    Err(r) => Err(r),
                },
                Err(r) => Err(r),
            },
            Err(r) => Err(r),
        },
        Err(r) => Err(r),
    }
}

/// `compileNode` (`Compiler.lean:430`) from `off + out.len()`, appended to `out`. A jump whose
/// target follows code not compiled yet is pushed as a placeholder (`fill 0` of the holes of
/// a condition, `Halt` for a `jmp`) and set once the target is known.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases m, 0int, 0int))]
pub fn compile_node_acc(
    c: Ctx,
    off: usize,
    m: &MTypedExpr,
    ctx: &Vec<Shared>,
    out: Vec<Instr>,
) -> Result<(Ctx, Vec<Instr>), CompileErr> {
    match m {
        MTypedExpr::Lit(Prim::Bool(b), _) => Ok((c, push_instr(out, Instr::PushBool(*b)))),
        MTypedExpr::Lit(Prim::Int(i), _) => Ok((c, push_instr(out, Instr::PushInt(*i)))),
        MTypedExpr::Lit(Prim::Str(s), _) => {
            let (c, r) = intern_lit(c, Lit::Str(clone_bytes(s)));
            Ok((c, push_instr(out, Instr::PushStr(r))))
        }
        MTypedExpr::Lit(Prim::Uid(u), _) => {
            let (c, r) = intern_lit(c, Lit::Uid(clone_uid(u)));
            Ok((c, push_instr(out, Instr::PushUid(r))))
        }
        MTypedExpr::Var(v, _) => Ok((c, push_instr(out, Instr::LoadVar(clone_var(v))))),
        MTypedExpr::Ite(cnd, thn, els, _) => {
            if is_true(cnd) {
                compile_at_acc(c, off, thn, ctx, out)
            } else if is_false(cnd) {
                compile_at_acc(c, off, els, ctx, out)
            } else {
                match add_nat(off, out.len()) {
                    Ok(base) => match cond_at(c, base, cnd, ctx, false) {
                        Ok((c, ci)) => {
                            let p = out.len();
                            let out = push_instrs(out, fill(0, &ci));
                            match compile_at_acc(c, off, thn, ctx, out) {
                                Ok((c, out)) => {
                                    let q = out.len();
                                    let out = push_instr(out, Instr::Halt);
                                    match add_nat(off, out.len()) {
                                        Ok(after_t) => match patch_holes(out, p, after_t, &ci) {
                                            Ok(out) => {
                                                match compile_at_acc(c, off, els, ctx, out) {
                                                    Ok((c, out)) => match add_nat(off, out.len()) {
                                                        Ok(lend) => match set_instr(
                                                            out,
                                                            q,
                                                            Instr::Jmp(lend),
                                                        ) {
                                                            Ok(out) => Ok((c, out)),
                                                            Err(r) => Err(r),
                                                        },
                                                        Err(r) => Err(r),
                                                    },
                                                    Err(r) => Err(r),
                                                }
                                            }
                                            Err(r) => Err(r),
                                        },
                                        Err(r) => Err(r),
                                    }
                                }
                                Err(r) => Err(r),
                            }
                        }
                        Err(r) => Err(r),
                    },
                    Err(r) => Err(r),
                }
            }
        }
        MTypedExpr::And(a, b, _) => {
            if is_true(a) {
                compile_at_acc(c, off, b, ctx, out)
            } else if is_true(b) {
                compile_at_acc(c, off, a, ctx, out)
            } else {
                match add_nat(off, out.len()) {
                    Ok(base) => match cond_at(c, base, a, ctx, false) {
                        Ok((c, ai)) => {
                            let p = out.len();
                            let out = push_instrs(out, fill(0, &ai));
                            match compile_at_acc(c, off, b, ctx, out) {
                                Ok((c, out)) => match short_end(out, off, p, &ai, false) {
                                    Ok(out) => Ok((c, out)),
                                    Err(r) => Err(r),
                                },
                                Err(r) => Err(r),
                            }
                        }
                        Err(r) => Err(r),
                    },
                    Err(r) => Err(r),
                }
            }
        }
        MTypedExpr::Or(a, b, _) => {
            if is_false(a) {
                compile_at_acc(c, off, b, ctx, out)
            } else if is_false(b) {
                compile_at_acc(c, off, a, ctx, out)
            } else {
                match add_nat(off, out.len()) {
                    Ok(base) => match cond_at(c, base, a, ctx, true) {
                        Ok((c, ai)) => {
                            let p = out.len();
                            let out = push_instrs(out, fill(0, &ai));
                            match compile_at_acc(c, off, b, ctx, out) {
                                Ok((c, out)) => match short_end(out, off, p, &ai, true) {
                                    Ok(out) => Ok((c, out)),
                                    Err(r) => Err(r),
                                },
                                Err(r) => Err(r),
                            }
                        }
                        Err(r) => Err(r),
                    },
                    Err(r) => Err(r),
                }
            }
        }
        MTypedExpr::UnaryApp(op, e, _) => match compile_at_acc(c, off, e, ctx, out) {
            Ok((c, out)) => Ok((c, push_instr(out, unary_instr(op)))),
            Err(r) => Err(r),
        },
        MTypedExpr::BinaryApp(op, a, b, _) => match compile_at_acc(c, off, a, ctx, out) {
            Ok((c, out)) => match shift(ctx) {
                Ok(ctx1) => match compile_at_acc(c, off, b, &ctx1, out) {
                    Ok((c, out)) => Ok((c, push_instr(out, binary_instr(op)))),
                    Err(r) => Err(r),
                },
                Err(r) => Err(r),
            },
            Err(r) => Err(r),
        },
        MTypedExpr::GetAttr(e, a, _) => match compile_at_acc(c, off, e, ctx, out) {
            Ok((c, out)) => Ok((
                c,
                push_instr(out, Instr::GetAttr(clone_bytes(a), attr_hint(e, a))),
            )),
            Err(r) => Err(r),
        },
        MTypedExpr::HasAttr(e, a, _) => match compile_at_acc(c, off, e, ctx, out) {
            Ok((c, out)) => Ok((c, push_instr(out, Instr::HasAttr(clone_bytes(a))))),
            Err(r) => Err(r),
        },
        MTypedExpr::ExtHasAttr(e, a, rest, _) => match compile_at_acc(c, off, e, ctx, out) {
            Ok((c, out)) => Ok((
                c,
                push_instr(out, Instr::HasAttrs(clone_bytes(a), clone_path(rest))),
            )),
            Err(r) => Err(r),
        },
        MTypedExpr::Set(es, _) => match compile_list_acc(es, off, c, clone_sctx(ctx), out) {
            Ok((c, out)) => Ok((c, push_instr(out, Instr::MkSet(es.len())))),
            Err(r) => Err(r),
        },
        MTypedExpr::Record(axs, _) => match compile_rec_acc(axs, off, c, clone_sctx(ctx), out) {
            Ok((c, out)) => Ok((c, push_instr(out, Instr::MkRecord(rec_keys(axs))))),
            Err(r) => Err(r),
        },
        MTypedExpr::Call(f, args, _) => match ext_op_of(f, args.len()) {
            Some(ops) => match compile_list_acc(args, off, c, clone_sctx(ctx), out) {
                Ok((c, out)) => Ok((c, push_instrs(out, ops))),
                Err(r) => Err(r),
            },
            None => match ctor_arg(args) {
                Some(s) => match fold_ctor(c, f, s) {
                    Ok((c, ci)) => Ok((c, push_instrs(out, ci))),
                    Err(r) => Err(r),
                },
                None => Err(CompileErr::CtorNeedsLiteral),
            },
        },
    }
}

/// `compileNode` (`Compiler.lean:430`).
pub fn compile_node(
    c: Ctx,
    base: usize,
    m: &MTypedExpr,
    ctx: &Vec<Shared>,
) -> Result<(Ctx, Vec<Instr>), CompileErr> {
    compile_node_acc(c, base, m, ctx, Vec::new())
}

/// `(es.mapM₁ fun x => compileOne x.val).run (off + out.len(), c, ctx)`, the code appended to
/// `out`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases es, 0int, 0int))]
pub fn compile_list_acc(
    es: &Vec<MTypedExpr>,
    off: usize,
    c: Ctx,
    ctx: Vec<Shared>,
    out: Vec<Instr>,
) -> Result<(Ctx, Vec<Instr>), CompileErr> {
    let mut c = c;
    let mut ctx = ctx;
    let mut out = out;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= es.len(),
        decreases es.len() - i
    ))]
    while i < es.len() {
        proof! { assert(decreases_to!(es => es[i as int])); }
        match compile_at_acc(c, off, &es[i], &ctx, out) {
            Ok((c1, out1)) => match shift(&ctx) {
                Ok(ctx1) => {
                    c = c1;
                    ctx = ctx1;
                    out = out1;
                }
                Err(r) => return Err(r),
            },
            Err(r) => return Err(r),
        }
        i += 1;
    }
    Ok((c, out))
}

/// `(axs.mapM₁ fun x => compileOne x.val.2).run (off + out.len(), c, ctx)`, the code appended
/// to `out`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases axs, 0int, 0int))]
pub fn compile_rec_acc(
    axs: &Vec<(Vec<u8>, MTypedExpr)>,
    off: usize,
    c: Ctx,
    ctx: Vec<Shared>,
    out: Vec<Instr>,
) -> Result<(Ctx, Vec<Instr>), CompileErr> {
    let mut c = c;
    let mut ctx = ctx;
    let mut out = out;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= axs.len(),
        decreases axs.len() - i
    ))]
    while i < axs.len() {
        proof! { assert(decreases_to!(axs => axs[i as int].1)); }
        match compile_at_acc(c, off, &axs[i].1, &ctx, out) {
            Ok((c1, out1)) => match shift(&ctx) {
                Ok(ctx1) => {
                    c = c1;
                    ctx = ctx1;
                    out = out1;
                }
                Err(r) => return Err(r),
            },
            Err(r) => return Err(r),
        }
        i += 1;
    }
    Ok((c, out))
}

/// `compileOne` (`Compiler.lean:521`), the `StateT` as the state passed and returned.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases m, 3int, 0int))]
pub fn compile_one(m: &MTypedExpr, st: St) -> Result<(Vec<Instr>, St), CompileErr> {
    let St { base, c, ctx } = st;
    match compile_at(c, base, m, &ctx) {
        Ok((c, ei)) => match add_nat(base, ei.len()) {
            Ok(b1) => match shift(&ctx) {
                Ok(ctx1) => Ok((
                    ei,
                    St {
                        base: b1,
                        c,
                        ctx: ctx1,
                    },
                )),
                Err(r) => Err(r),
            },
            Err(r) => Err(r),
        },
        Err(r) => Err(r),
    }
}

/// `(es.mapM₁ fun x => compileOne x.val).run st`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases es, 0int, 0int))]
pub fn compile_list(es: &Vec<MTypedExpr>, st: St) -> Result<(Vec<Vec<Instr>>, St), CompileErr> {
    let mut bodies = Vec::new();
    let mut st = st;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= es.len(),
        decreases es.len() - i
    ))]
    while i < es.len() {
        proof! { assert(decreases_to!(es => es[i as int])); }
        match compile_one(&es[i], st) {
            Ok((ei, st1)) => {
                bodies.push(ei);
                st = st1;
            }
            Err(r) => return Err(r),
        }
        i += 1;
    }
    Ok((bodies, st))
}

/// `(axs.mapM₁ fun x => compileOne x.val.2).run st`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases axs, 0int, 0int))]
pub fn compile_rec(
    axs: &Vec<(Vec<u8>, MTypedExpr)>,
    st: St,
) -> Result<(Vec<Vec<Instr>>, St), CompileErr> {
    let mut bodies = Vec::new();
    let mut st = st;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= axs.len(),
        decreases axs.len() - i
    ))]
    while i < axs.len() {
        proof! { assert(decreases_to!(axs => axs[i as int].1)); }
        match compile_one(&axs[i].1, st) {
            Ok((ei, st1)) => {
                bodies.push(ei);
                st = st1;
            }
            Err(r) => return Err(r),
        }
        i += 1;
    }
    Ok((bodies, st))
}

/// `compileExpr` (`Compiler.lean:535`) from `off + out.len()`, appended to `out`.
pub fn compile_expr_acc(
    lits: Vec<Lit>,
    off: usize,
    m: &MTypedExpr,
    out: Vec<Instr>,
) -> Result<(Vec<Lit>, Vec<Instr>), CompileErr> {
    match compile_at_acc(Ctx { lits }, off, m, &Vec::new(), out) {
        Ok((c, out)) => Ok((c.lits, out)),
        Err(r) => Err(r),
    }
}

/// `compileExpr` (`Compiler.lean:535`).
pub fn compile_expr(
    lits: Vec<Lit>,
    base: usize,
    m: &MTypedExpr,
) -> Result<(Vec<Lit>, Vec<Instr>), CompileErr> {
    compile_expr_acc(lits, base, m, Vec::new())
}

/// `internLitA` (`Compiler.lean:540`).
pub fn intern_lit_a(lits: Vec<Lit>, l: Lit) -> (Vec<Lit>, usize) {
    let (c, r) = intern_lit(Ctx { lits }, l);
    (c.lits, r)
}
