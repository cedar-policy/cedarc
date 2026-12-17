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

//! `Merged.atypeAll` (`spec/CedarcSpec/Exec/MergedTyping.lean`): the typing of one
//! expression in all request environments at once, one output per environment.

use crate::caps::*;
use crate::clone::*;
use crate::comb::*;
use crate::comb_attr::*;
use crate::comb_call::*;
use crate::lub::*;
use crate::types::*;
use alloc::boxed::Box;
use alloc::rc::Rc;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `kid0E`, `kid1E`, `kid2E` (`MergedTyping.lean:319-333`; `k` = 0, 1, 2), cloned.
pub fn kid(k: u8, y: &Expr) -> Expr {
    match y {
        Expr::Ite(a, b, c) => {
            if k == 0 {
                clone_expr(a)
            } else if k == 1 {
                clone_expr(b)
            } else {
                clone_expr(c)
            }
        }
        Expr::And(a, b) => {
            if k == 0 {
                clone_expr(a)
            } else if k == 1 {
                clone_expr(b)
            } else {
                clone_expr(y)
            }
        }
        Expr::Or(a, b) => {
            if k == 0 {
                clone_expr(a)
            } else if k == 1 {
                clone_expr(b)
            } else {
                clone_expr(y)
            }
        }
        Expr::UnaryApp(_, a) => {
            if k == 0 {
                clone_expr(a)
            } else {
                clone_expr(y)
            }
        }
        Expr::BinaryApp(_, a, b) => {
            if k == 0 {
                clone_expr(a)
            } else if k == 1 {
                clone_expr(b)
            } else {
                clone_expr(y)
            }
        }
        Expr::GetAttr(a, _) => {
            if k == 0 {
                clone_expr(a)
            } else {
                clone_expr(y)
            }
        }
        Expr::HasAttr(a, _) => {
            if k == 0 {
                clone_expr(a)
            } else {
                clone_expr(y)
            }
        }
        Expr::ExtHasAttr(a, _, _) => {
            if k == 0 {
                clone_expr(a)
            } else {
                clone_expr(y)
            }
        }
        _ => clone_expr(y),
    }
}

/// `kid k y` by reference.
pub fn kid_ref(k: u8, y: &Expr) -> &Expr {
    match y {
        Expr::Ite(a, b, c) => {
            if k == 0 {
                a
            } else if k == 1 {
                b
            } else {
                c
            }
        }
        Expr::And(a, b) => {
            if k == 0 {
                a
            } else if k == 1 {
                b
            } else {
                y
            }
        }
        Expr::Or(a, b) => {
            if k == 0 {
                a
            } else if k == 1 {
                b
            } else {
                y
            }
        }
        Expr::UnaryApp(_, a) => {
            if k == 0 {
                a
            } else {
                y
            }
        }
        Expr::BinaryApp(_, a, b) => {
            if k == 0 {
                a
            } else if k == 1 {
                b
            } else {
                y
            }
        }
        Expr::GetAttr(a, _) => {
            if k == 0 {
                a
            } else {
                y
            }
        }
        Expr::HasAttr(a, _) => {
            if k == 0 {
                a
            } else {
                y
            }
        }
        Expr::ExtHasAttr(a, _, _) => {
            if k == 0 {
                a
            } else {
                y
            }
        }
        _ => y,
    }
}

/// `rs[i]`, replaced in `rs` by `Out::Dead`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i < old(rs).len(),
    ensures final(rs).len() == old(rs).len()
))]
pub fn take_out(rs: &mut Vec<Out>, i: usize) -> Out {
    let mut o = Out::Dead;
    core::mem::swap(&mut rs[i], &mut o);
    o
}

/// `elemsE` (`MergedTyping.lean:335`), cloned.
pub fn elems_e(y: &Expr) -> Vec<Expr> {
    match y {
        Expr::Set(xs) => clone_exprs(xs),
        Expr::Call(_, xs) => clone_exprs(xs),
        _ => Vec::new(),
    }
}

/// `fieldsE` (`MergedTyping.lean:340`), cloned.
pub fn fields_e(y: &Expr) -> Vec<(Vec<u8>, Expr)> {
    match y {
        Expr::Record(axs) => clone_attr_exprs(axs),
        _ => Vec::new(),
    }
}

/// `headE` (`MergedTyping.lean:344`), cloned.
pub fn head_e(xs: &Vec<Expr>) -> Expr {
    if xs.len() == 0 {
        Expr::Lit(Prim::Bool(false))
    } else {
        clone_expr(&xs[0])
    }
}

/// `headRE` (`MergedTyping.lean:348`), cloned.
pub fn head_re(axs: &Vec<(Vec<u8>, Expr)>) -> Expr {
    if axs.len() == 0 {
        Expr::Lit(Prim::Bool(false))
    } else {
        clone_expr(&axs[0].1)
    }
}

/// `downE (kid k) sts`.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.len() == sts.len()))]
pub fn down(k: u8, sts: &Vec<In>) -> Vec<In> {
    let mut out = Vec::with_capacity(sts.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= sts.len(), out.len() == i,
        decreases sts.len() - i
    ))]
    while i < sts.len() {
        match &sts[i] {
            In::Dead => out.push(In::Dead),
            In::Live(y, c) => out.push(In::Live(kid(k, y), clone_caps(c))),
        }
        i += 1;
    }
    out
}

/// `ffIn (kid k) st r1`.
pub fn ff_in(k: u8, st: &In, r1: &Out) -> In {
    match st {
        In::Dead => In::Dead,
        In::Live(y, c) => match r1 {
            Out::Typed(s1, _, c1) => match as_bool(&s1.ty) {
                Some(BoolType::FF) => In::Dead,
                _ => In::Live(kid(k, y), caps_union(c, c1)),
            },
            _ => In::Dead,
        },
    }
}

/// `ttIn (kid k) st r1`.
pub fn tt_in(k: u8, st: &In, r1: &Out) -> In {
    match st {
        In::Dead => In::Dead,
        In::Live(y, c) => match r1 {
            Out::Typed(s1, _, _) => match as_bool(&s1.ty) {
                Some(BoolType::TT) => In::Dead,
                _ => In::Live(kid(k, y), clone_caps(c)),
            },
            _ => In::Dead,
        },
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => requires rs1.len() == sts.len() ensures r.len() == sts.len()))]
pub fn ff_ins(k: u8, sts: &Vec<In>, rs1: &Vec<Out>) -> Vec<In> {
    let mut out = Vec::with_capacity(sts.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= sts.len(), out.len() == i, rs1.len() == sts.len(),
        decreases sts.len() - i
    ))]
    while i < sts.len() {
        out.push(ff_in(k, &sts[i], &rs1[i]));
        i += 1;
    }
    out
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => requires rs1.len() == sts.len() ensures r.len() == sts.len()))]
pub fn tt_ins(k: u8, sts: &Vec<In>, rs1: &Vec<Out>) -> Vec<In> {
    let mut out = Vec::with_capacity(sts.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= sts.len(), out.len() == i, rs1.len() == sts.len(),
        decreases sts.len() - i
    ))]
    while i < sts.len() {
        out.push(tt_in(k, &sts[i], &rs1[i]));
        i += 1;
    }
    out
}

pub fn slim_ann(r: &Out) -> Ann {
    match r {
        Out::Dead => Ann::Dead,
        Out::Error => Ann::Error,
        Out::Typed(s, _, _) => Ann::Typed(Rc::clone(s)),
    }
}

/// `rs.map slimAnn`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn anns_of(rs: &Vec<Out>) -> Vec<Ann> {
    let mut out = Vec::with_capacity(rs.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rs.len(), out.len() == i,
        decreases rs.len() - i
    ))]
    while i < rs.len() {
        out.push(slim_ann(&rs[i]));
        i += 1;
    }
    out
}

/// `sts.map (leafOut (typeOfLit p))`.
#[cfg_attr(verus_keep_ghost, verus_spec(r => requires envs.len() == sts.len() ensures r.len() == sts.len()))]
pub fn lit_outs(p: &Prim, envs: &Vec<Env>, sts: &Vec<In>) -> Vec<Out> {
    let mut out = Vec::with_capacity(sts.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= sts.len(), out.len() == i, envs.len() == sts.len(),
        decreases sts.len() - i
    ))]
    while i < sts.len() {
        match &sts[i] {
            In::Dead => out.push(Out::Dead),
            In::Live(_, _) => out.push(type_of_lit(p, &envs[i])),
        }
        i += 1;
    }
    out
}

/// The `var` case: `typeOfLit` of the environment's action for `action`, `typeOfVar` otherwise.
pub fn var_out(v: &Var, env: &Env) -> Out {
    match v {
        Var::Action => type_of_lit(&Prim::Uid(clone_uid(&env.reqty.action)), env),
        _ => type_of_var(v, env),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => requires envs.len() == sts.len() ensures r.len() == sts.len()))]
pub fn var_outs(v: &Var, envs: &Vec<Env>, sts: &Vec<In>) -> Vec<Out> {
    let mut out = Vec::with_capacity(sts.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= sts.len(), out.len() == i, envs.len() == sts.len(),
        decreases sts.len() - i
    ))]
    while i < sts.len() {
        match &sts[i] {
            In::Dead => out.push(Out::Dead),
            In::Live(_, _) => out.push(var_out(v, &envs[i])),
        }
        i += 1;
    }
    out
}

/// `andOut st r1 r2`.
pub fn and_out(st: &In, r1: Out, r2: Out) -> Out {
    match st {
        In::Dead => Out::Dead,
        In::Live(_, _) => match r1 {
            Out::Typed(s1, e1, c1) => type_of_and(s1, e1, &c1, r2),
            _ => Out::Error,
        },
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => requires rs1.len() == sts.len(), rs2.len() == sts.len() ensures r.len() == sts.len()))]
pub fn and_outs(sts: &Vec<In>, mut rs1: Vec<Out>, mut rs2: Vec<Out>) -> Vec<Out> {
    let mut out = Vec::with_capacity(sts.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= sts.len(), out.len() == i, rs1.len() == sts.len(), rs2.len() == sts.len(),
        decreases sts.len() - i
    ))]
    while i < sts.len() {
        let r1 = take_out(&mut rs1, i);
        let r2 = take_out(&mut rs2, i);
        out.push(and_out(&sts[i], r1, r2));
        i += 1;
    }
    out
}

/// `iteOut st r1 r2 r3`.
pub fn ite_out(st: &In, r1: Out, r2: Out, r3: Out) -> Out {
    match st {
        In::Dead => Out::Dead,
        In::Live(_, _) => match r1 {
            Out::Typed(s1, e1, c1) => type_of_if(&s1, e1, &c1, r2, r3),
            _ => Out::Error,
        },
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => requires rs1.len() == sts.len(), rs2.len() == sts.len(), rs3.len() == sts.len() ensures r.len() == sts.len()))]
pub fn ite_outs(
    sts: &Vec<In>,
    mut rs1: Vec<Out>,
    mut rs2: Vec<Out>,
    mut rs3: Vec<Out>,
) -> Vec<Out> {
    let mut out = Vec::with_capacity(sts.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= sts.len(), out.len() == i, rs1.len() == sts.len(), rs2.len() == sts.len(), rs3.len() == sts.len(),
        decreases sts.len() - i
    ))]
    while i < sts.len() {
        let r1 = take_out(&mut rs1, i);
        let r2 = take_out(&mut rs2, i);
        let r3 = take_out(&mut rs3, i);
        out.push(ite_out(&sts[i], r1, r2, r3));
        i += 1;
    }
    out
}

/// `getAttrOut a st r1`.
pub fn get_attr_out(a: &Vec<u8>, env: &Env, st: &In, r1: Out) -> Out {
    match st {
        In::Dead => Out::Dead,
        In::Live(y, c) => match r1 {
            Out::Typed(s1, e1, _) => type_of_get_attr(&s1, e1, kid_ref(0, y), a, c, env),
            _ => Out::Error,
        },
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => requires envs.len() == sts.len(), rs1.len() == sts.len() ensures r.len() == sts.len()))]
pub fn get_attr_outs(a: &Vec<u8>, envs: &Vec<Env>, sts: &Vec<In>, mut rs1: Vec<Out>) -> Vec<Out> {
    let mut out = Vec::with_capacity(sts.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= sts.len(), out.len() == i, envs.len() == sts.len(), rs1.len() == sts.len(),
        decreases sts.len() - i
    ))]
    while i < sts.len() {
        let r1 = take_out(&mut rs1, i);
        out.push(get_attr_out(a, &envs[i], &sts[i], r1));
        i += 1;
    }
    out
}

/// `orOut st r1 r2`.
pub fn or_out(st: &In, r1: Out, r2: Out) -> Out {
    match st {
        In::Dead => Out::Dead,
        In::Live(_, _) => match r1 {
            Out::Typed(s1, e1, c1) => type_of_or(s1, e1, &c1, r2),
            _ => Out::Error,
        },
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => requires rs1.len() == sts.len(), rs2.len() == sts.len() ensures r.len() == sts.len()))]
pub fn or_outs(sts: &Vec<In>, mut rs1: Vec<Out>, mut rs2: Vec<Out>) -> Vec<Out> {
    let mut out = Vec::with_capacity(sts.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= sts.len(), out.len() == i, rs1.len() == sts.len(), rs2.len() == sts.len(),
        decreases sts.len() - i
    ))]
    while i < sts.len() {
        let r1 = take_out(&mut rs1, i);
        let r2 = take_out(&mut rs2, i);
        out.push(or_out(&sts[i], r1, r2));
        i += 1;
    }
    out
}

/// `unaryOut op st r1`.
pub fn unary_out(op: &UnaryOp, st: &In, r1: Out) -> Out {
    match st {
        In::Dead => Out::Dead,
        In::Live(_, _) => match r1 {
            Out::Typed(s1, e1, _) => type_of_unary_app(op, &s1, e1),
            _ => Out::Error,
        },
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => requires rs1.len() == sts.len() ensures r.len() == sts.len()))]
pub fn unary_outs(op: &UnaryOp, sts: &Vec<In>, mut rs1: Vec<Out>) -> Vec<Out> {
    let mut out = Vec::with_capacity(sts.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= sts.len(), out.len() == i, rs1.len() == sts.len(),
        decreases sts.len() - i
    ))]
    while i < sts.len() {
        let r1 = take_out(&mut rs1, i);
        out.push(unary_out(op, &sts[i], r1));
        i += 1;
    }
    out
}

/// `binaryOut op st r1 r2`.
pub fn binary_out(op: &BinaryOp, env: &Env, st: &In, r1: Out, r2: Out) -> Out {
    match st {
        In::Dead => Out::Dead,
        In::Live(y, c) => match r1 {
            Out::Typed(s1, e1, _) => match r2 {
                Out::Typed(s2, e2, _) => {
                    type_of_binary_app(op, &s1, e1, &s2, e2, kid_ref(0, y), kid_ref(1, y), c, env)
                }
                _ => Out::Error,
            },
            _ => Out::Error,
        },
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => requires envs.len() == sts.len(), rs1.len() == sts.len(), rs2.len() == sts.len() ensures r.len() == sts.len()))]
pub fn binary_outs(
    op: &BinaryOp,
    envs: &Vec<Env>,
    sts: &Vec<In>,
    mut rs1: Vec<Out>,
    mut rs2: Vec<Out>,
) -> Vec<Out> {
    let mut out = Vec::with_capacity(sts.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= sts.len(), out.len() == i, envs.len() == sts.len(), rs1.len() == sts.len(), rs2.len() == sts.len(),
        decreases sts.len() - i
    ))]
    while i < sts.len() {
        let r1 = take_out(&mut rs1, i);
        let r2 = take_out(&mut rs2, i);
        out.push(binary_out(op, &envs[i], &sts[i], r1, r2));
        i += 1;
    }
    out
}

/// `hasAttrOut a st r1`.
pub fn has_attr_out(a: &Vec<u8>, env: &Env, st: &In, r1: Out) -> Out {
    match st {
        In::Dead => Out::Dead,
        In::Live(y, c) => match r1 {
            Out::Typed(s1, e1, _) => type_of_has_attr(&s1, e1, kid_ref(0, y), a, c, env),
            _ => Out::Error,
        },
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => requires envs.len() == sts.len(), rs1.len() == sts.len() ensures r.len() == sts.len()))]
pub fn has_attr_outs(a: &Vec<u8>, envs: &Vec<Env>, sts: &Vec<In>, mut rs1: Vec<Out>) -> Vec<Out> {
    let mut out = Vec::with_capacity(sts.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= sts.len(), out.len() == i, envs.len() == sts.len(), rs1.len() == sts.len(),
        decreases sts.len() - i
    ))]
    while i < sts.len() {
        let r1 = take_out(&mut rs1, i);
        out.push(has_attr_out(a, &envs[i], &sts[i], r1));
        i += 1;
    }
    out
}

/// `extHasAttrOut a as st r1`.
pub fn ext_has_attr_out(a: &Vec<u8>, rest: &Vec<Vec<u8>>, env: &Env, st: &In, r1: Out) -> Out {
    match st {
        In::Dead => Out::Dead,
        In::Live(y, c) => match r1 {
            Out::Typed(s1, e1, _) => {
                type_of_ext_has_attr_node(&s1, e1, kid_ref(0, y), a, rest, c, env)
            }
            _ => Out::Error,
        },
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => requires envs.len() == sts.len(), rs1.len() == sts.len() ensures r.len() == sts.len()))]
pub fn ext_has_attr_outs(
    a: &Vec<u8>,
    rest: &Vec<Vec<u8>>,
    envs: &Vec<Env>,
    sts: &Vec<In>,
    mut rs1: Vec<Out>,
) -> Vec<Out> {
    let mut out = Vec::with_capacity(sts.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= sts.len(), out.len() == i, envs.len() == sts.len(), rs1.len() == sts.len(),
        decreases sts.len() - i
    ))]
    while i < sts.len() {
        let r1 = take_out(&mut rs1, i);
        out.push(ext_has_attr_out(a, rest, &envs[i], &sts[i], r1));
        i += 1;
    }
    out
}

/// `resOf r` (`MergedTyping.lean:314`): a dead result is an error.
pub fn res_of(r: Out) -> Out {
    match r {
        Out::Typed(_, _, _) => r,
        _ => Out::Error,
    }
}

/// `headE` of the elements of `y` from position `j` (`headE (List.drop j (elemsE y))`).
pub fn elem_e(j: usize, y: &Expr) -> Expr {
    match y {
        Expr::Set(xs) => elem_at(j, xs),
        Expr::Call(_, xs) => elem_at(j, xs),
        _ => Expr::Lit(Prim::Bool(false)),
    }
}

pub fn elem_at(j: usize, xs: &Vec<Expr>) -> Expr {
    if j < xs.len() {
        clone_expr(&xs[j])
    } else {
        Expr::Lit(Prim::Bool(false))
    }
}

/// `headRE` of the fields of `y` from position `j` (`headRE (List.drop j (fieldsE y))`).
pub fn field_e(j: usize, y: &Expr) -> Expr {
    match y {
        Expr::Record(axs) => {
            if j < axs.len() {
                clone_expr(&axs[j].1)
            } else {
                Expr::Lit(Prim::Bool(false))
            }
        }
        _ => Expr::Lit(Prim::Bool(false)),
    }
}

/// The inputs of element `j` of a set or call (`rec` false) or of field `j` of a record
/// (`rec` true) whose inputs are `sts`: `downE headE` after `j` times `downE List.tail`
/// (`downE headRE` for a record).
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.len() == sts.len()))]
pub fn elem_ins(rec: bool, j: usize, sts: &Vec<In>) -> Vec<In> {
    let mut out = Vec::with_capacity(sts.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= sts.len(), out.len() == i,
        decreases sts.len() - i
    ))]
    while i < sts.len() {
        out.push(elem_in(rec, j, &sts[i]));
        i += 1;
    }
    out
}

/// One environment of `elem_ins`.
pub fn elem_in(rec: bool, j: usize, st: &In) -> In {
    match st {
        In::Dead => In::Dead,
        In::Live(y, c) => {
            if rec {
                In::Live(field_e(j, y), clone_caps(c))
            } else {
                In::Live(elem_e(j, y), clone_caps(c))
            }
        }
    }
}

/// The results of element `k` in environment `i`, for every `k`, with `resOf`, moved out of
/// `cols`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires forall|q: int| 0 <= q < old(cols).len() ==> i < (#[trigger] old(cols)@[q]).len()
    ensures final(cols).len() == old(cols).len(),
        forall|q: int| 0 <= q < final(cols).len() ==> (#[trigger] final(cols)@[q]).len() == old(cols)@[q].len()
))]
pub fn column(i: usize, cols: &mut Vec<Vec<Out>>) -> Vec<Out> {
    let mut out = Vec::with_capacity(cols.len());
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= cols.len(), cols.len() == old(cols).len(),
            forall|q: int| 0 <= q < cols.len() ==> (#[trigger] cols@[q]).len() == old(cols)@[q].len(),
            forall|q: int| 0 <= q < old(cols).len() ==> i < (#[trigger] old(cols)@[q]).len(),
        decreases cols.len() - k
    ))]
    while k < cols.len() {
        out.push(res_of(take_out(&mut cols[k], i)));
        k += 1;
    }
    out
}

/// The second component of `atypeAllList xs sts`, from the results `cols[k]` of element
/// `k`: per environment, `none` if dead, otherwise the elements' results.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires forall|k: int| 0 <= k < cols.len() ==> #[trigger] cols@[k].len() == sts.len()
    ensures r.len() == sts.len()
))]
pub fn list_rss(sts: &Vec<In>, mut cols: Vec<Vec<Out>>) -> Vec<Option<Vec<Out>>> {
    let mut out = Vec::with_capacity(sts.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= sts.len(), out.len() == i,
            forall|k: int| 0 <= k < cols.len() ==> #[trigger] cols@[k].len() == sts.len(),
        decreases sts.len() - i
    ))]
    while i < sts.len() {
        match &sts[i] {
            In::Dead => out.push(None),
            In::Live(_, _) => out.push(Some(column(i, &mut cols))),
        }
        i += 1;
    }
    out
}

/// The results of field `k` in environment `i`, for every `k`, with `resOf` and the
/// field's attribute, moved out of `cols`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires axs.len() == old(cols).len(), forall|q: int| 0 <= q < old(cols).len() ==> i < (#[trigger] old(cols)@[q]).len()
    ensures final(cols).len() == old(cols).len(),
        forall|q: int| 0 <= q < final(cols).len() ==> (#[trigger] final(cols)@[q]).len() == old(cols)@[q].len()
))]
pub fn rec_column(
    i: usize,
    axs: &Vec<(Vec<u8>, Expr)>,
    cols: &mut Vec<Vec<Out>>,
) -> Vec<(Vec<u8>, Out)> {
    let mut out = Vec::with_capacity(cols.len());
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= cols.len(), axs.len() == cols.len(), cols.len() == old(cols).len(),
            forall|q: int| 0 <= q < cols.len() ==> (#[trigger] cols@[q]).len() == old(cols)@[q].len(),
            forall|q: int| 0 <= q < old(cols).len() ==> i < (#[trigger] old(cols)@[q]).len(),
        decreases cols.len() - k
    ))]
    while k < cols.len() {
        out.push((clone_bytes(&axs[k].0), res_of(take_out(&mut cols[k], i))));
        k += 1;
    }
    out
}

/// The second component of `atypeAllRec axs sts`, from the results `cols[k]` of field `k`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires axs.len() == cols.len(), forall|k: int| 0 <= k < cols.len() ==> #[trigger] cols@[k].len() == sts.len()
    ensures r.len() == sts.len()
))]
pub fn rec_rss(
    sts: &Vec<In>,
    axs: &Vec<(Vec<u8>, Expr)>,
    mut cols: Vec<Vec<Out>>,
) -> Vec<Option<Vec<(Vec<u8>, Out)>>> {
    let mut out = Vec::with_capacity(sts.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= sts.len(), out.len() == i, axs.len() == cols.len(),
            forall|k: int| 0 <= k < cols.len() ==> #[trigger] cols@[k].len() == sts.len(),
        decreases sts.len() - i
    ))]
    while i < sts.len() {
        match &sts[i] {
            In::Dead => out.push(None),
            In::Live(_, _) => out.push(Some(rec_column(i, axs, &mut cols))),
        }
        i += 1;
    }
    out
}

/// `rss[i]`, replaced in `rss` by `None`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i < old(rss).len(),
    ensures final(rss).len() == old(rss).len()
))]
pub fn take_opt_outs(rss: &mut Vec<Option<Vec<Out>>>, i: usize) -> Option<Vec<Out>> {
    let mut o = None;
    core::mem::swap(&mut rss[i], &mut o);
    o
}

/// `setOut r`.
pub fn set_out(r: Option<Vec<Out>>) -> Out {
    match r {
        None => Out::Dead,
        Some(rs) => type_of_set(rs),
    }
}

/// `rss.map setOut`.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.len() == rss.len()))]
pub fn set_outs(mut rss: Vec<Option<Vec<Out>>>) -> Vec<Out> {
    let mut out = Vec::with_capacity(rss.len());
    let mut i = 0;
    proof_decl! { let ghost n = rss.len(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rss.len(), out.len() == i, rss.len() == n,
        decreases rss.len() - i
    ))]
    while i < rss.len() {
        out.push(set_out(take_opt_outs(&mut rss, i)));
        i += 1;
    }
    out
}

/// `recordOut r`.
pub fn record_out(r: &Option<Vec<(Vec<u8>, Out)>>) -> Out {
    match r {
        None => Out::Dead,
        Some(ars) => type_of_record(ars),
    }
}

/// `rss.map recordOut`.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.len() == rss.len()))]
pub fn record_outs(rss: &Vec<Option<Vec<(Vec<u8>, Out)>>>) -> Vec<Out> {
    let mut out = Vec::with_capacity(rss.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rss.len(), out.len() == i,
        decreases rss.len() - i
    ))]
    while i < rss.len() {
        out.push(record_out(&rss[i]));
        i += 1;
    }
    out
}

/// `callOut f st r`.
pub fn call_out(f: &ExtFun, st: &In, r: &Option<Vec<Out>>) -> Out {
    match st {
        In::Dead => Out::Dead,
        In::Live(y, _) => match r {
            Some(rs) => type_of_call(f, rs, &elems_e(y)),
            None => Out::Dead,
        },
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => requires rss.len() == sts.len() ensures r.len() == sts.len()))]
pub fn call_outs(f: &ExtFun, sts: &Vec<In>, rss: &Vec<Option<Vec<Out>>>) -> Vec<Out> {
    let mut out = Vec::with_capacity(sts.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= sts.len(), out.len() == i, rss.len() == sts.len(),
        decreases sts.len() - i
    ))]
    while i < sts.len() {
        out.push(call_out(f, &sts[i], &rss[i]));
        i += 1;
    }
    out
}

/// `atypeAll x sts`, environment `i` of `sts` being `envs[i]`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires envs.len() == sts.len()
    ensures r.1.len() == sts.len()
    decreases expr_size(x), 0int
))]
pub fn atype_all(x: Expr, envs: &Vec<Env>, sts: &Vec<In>) -> (MTypedExpr, Vec<Out>) {
    match x {
        Expr::Lit(p) => {
            let rs = lit_outs(&p, envs, sts);
            let anns = anns_of(&rs);
            (MTypedExpr::Lit(p, anns), rs)
        }
        Expr::Var(v) => {
            let rs = var_outs(&v, envs, sts);
            let anns = anns_of(&rs);
            (MTypedExpr::Var(v, anns), rs)
        }
        Expr::Ite(x1, x2, x3) => {
            let (m1, rs1) = atype_all(clone_expr(&x1), envs, &down(0, sts));
            let (m2, rs2) = atype_all(clone_expr(&x2), envs, &ff_ins(1, sts, &rs1));
            let (m3, rs3) = atype_all(clone_expr(&x3), envs, &tt_ins(2, sts, &rs1));
            let rs = ite_outs(sts, rs1, rs2, rs3);
            let anns = anns_of(&rs);
            (
                MTypedExpr::Ite(Box::new(m1), Box::new(m2), Box::new(m3), anns),
                rs,
            )
        }
        Expr::And(x1, x2) => {
            let (m1, rs1) = atype_all(clone_expr(&x1), envs, &down(0, sts));
            let (m2, rs2) = atype_all(clone_expr(&x2), envs, &ff_ins(1, sts, &rs1));
            let rs = and_outs(sts, rs1, rs2);
            let anns = anns_of(&rs);
            (MTypedExpr::And(Box::new(m1), Box::new(m2), anns), rs)
        }
        Expr::Or(x1, x2) => {
            let (m1, rs1) = atype_all(clone_expr(&x1), envs, &down(0, sts));
            let (m2, rs2) = atype_all(clone_expr(&x2), envs, &tt_ins(1, sts, &rs1));
            let rs = or_outs(sts, rs1, rs2);
            let anns = anns_of(&rs);
            (MTypedExpr::Or(Box::new(m1), Box::new(m2), anns), rs)
        }
        Expr::UnaryApp(op, x1) => {
            let (m1, rs1) = atype_all(clone_expr(&x1), envs, &down(0, sts));
            let rs = unary_outs(&op, sts, rs1);
            let anns = anns_of(&rs);
            (MTypedExpr::UnaryApp(op, Box::new(m1), anns), rs)
        }
        Expr::BinaryApp(op, x1, x2) => {
            let (m1, rs1) = atype_all(clone_expr(&x1), envs, &down(0, sts));
            let (m2, rs2) = atype_all(clone_expr(&x2), envs, &down(1, sts));
            let rs = binary_outs(&op, envs, sts, rs1, rs2);
            let anns = anns_of(&rs);
            (
                MTypedExpr::BinaryApp(op, Box::new(m1), Box::new(m2), anns),
                rs,
            )
        }
        Expr::GetAttr(x1, a) => {
            let (m1, rs1) = atype_all(clone_expr(&x1), envs, &down(0, sts));
            let rs = get_attr_outs(&a, envs, sts, rs1);
            let anns = anns_of(&rs);
            (MTypedExpr::GetAttr(Box::new(m1), a, anns), rs)
        }
        Expr::HasAttr(x1, a) => {
            let (m1, rs1) = atype_all(clone_expr(&x1), envs, &down(0, sts));
            let rs = has_attr_outs(&a, envs, sts, rs1);
            let anns = anns_of(&rs);
            (MTypedExpr::HasAttr(Box::new(m1), a, anns), rs)
        }
        Expr::ExtHasAttr(x1, a, rest) => {
            let (m1, rs1) = atype_all(clone_expr(&x1), envs, &down(0, sts));
            let rs = ext_has_attr_outs(&a, &rest, envs, sts, rs1);
            let anns = anns_of(&rs);
            (MTypedExpr::ExtHasAttr(Box::new(m1), a, rest, anns), rs)
        }
        Expr::Set(xs) => {
            let (ms, cols) = atype_all_list(&xs, envs, sts);
            let rss = list_rss(sts, cols);
            let rs = set_outs(rss);
            let anns = anns_of(&rs);
            (MTypedExpr::Set(ms, anns), rs)
        }
        Expr::Record(axs) => {
            let (ms, cols) = atype_all_rec(&axs, envs, sts);
            let rss = rec_rss(sts, &axs, cols);
            let rs = record_outs(&rss);
            let anns = anns_of(&rs);
            (MTypedExpr::Record(ms, anns), rs)
        }
        Expr::Call(f, xs) => {
            let (ms, cols) = atype_all_list(&xs, envs, sts);
            let rss = list_rss(sts, cols);
            let rs = call_outs(&f, sts, &rss);
            let anns = anns_of(&rs);
            (MTypedExpr::Call(f, ms, anns), rs)
        }
    }
}

/// `atypeAllList xs (downE elemsE sts)`, `sts` the inputs of the set or call: the `MTypedExpr`
/// of each element and, for element `k`, its result per environment (`cols[k]`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires envs.len() == sts.len()
    ensures forall|k: int| 0 <= k < r.1.len() ==> #[trigger] r.1@[k].len() == sts.len()
    decreases exprs_size(xs@), 1int
))]
pub fn atype_all_list(
    xs: &Vec<Expr>,
    envs: &Vec<Env>,
    sts: &Vec<In>,
) -> (Vec<MTypedExpr>, Vec<Vec<Out>>) {
    let mut ms = Vec::with_capacity(xs.len());
    let mut cols: Vec<Vec<Out>> = Vec::with_capacity(xs.len());
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= xs.len(), envs.len() == sts.len(),
            forall|k: int| 0 <= k < cols.len() ==> #[trigger] cols@[k].len() == sts.len(),
        decreases xs.len() - j
    ))]
    while j < xs.len() {
        proof! { lemma_exprs_size_index(xs@, j as int); }
        let (m, rs) = atype_all(clone_expr(&xs[j]), envs, &elem_ins(false, j, sts));
        ms.push(m);
        cols.push(rs);
        j += 1;
    }
    (ms, cols)
}

/// `atypeAllRec axs (downE fieldsE sts)`, as `atype_all_list`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires envs.len() == sts.len()
    ensures r.1.len() == axs.len(),
        forall|k: int| 0 <= k < r.1.len() ==> #[trigger] r.1@[k].len() == sts.len()
    decreases rec_size(axs@), 1int
))]
pub fn atype_all_rec(
    axs: &Vec<(Vec<u8>, Expr)>,
    envs: &Vec<Env>,
    sts: &Vec<In>,
) -> (Vec<(Vec<u8>, MTypedExpr)>, Vec<Vec<Out>>) {
    let mut ms = Vec::with_capacity(axs.len());
    let mut cols: Vec<Vec<Out>> = Vec::with_capacity(axs.len());
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= axs.len(), cols.len() == j, envs.len() == sts.len(),
            forall|k: int| 0 <= k < cols.len() ==> #[trigger] cols@[k].len() == sts.len(),
        decreases axs.len() - j
    ))]
    while j < axs.len() {
        proof! { lemma_rec_size_index(axs@, j as int); }
        let (m, rs) = atype_all(clone_expr(&axs[j].1), envs, &elem_ins(true, j, sts));
        ms.push((clone_bytes(&axs[j].0), m));
        cols.push(rs);
        j += 1;
    }
    (ms, cols)
}
