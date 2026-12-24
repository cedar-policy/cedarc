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

//! `CedarcSpec/Exec/Normalize.lean` (40-276): the conjuncts of a condition re-associated to
//! the right from the first one that shares a node with a later one, then cut after the
//! leading safe conjuncts of the first condition, with the merged typing rewritten along, and
//! `Merged.andSlim`, `Merged.notSlim` (`MergedTyping.lean:199,217`).
//!
//! A Lean list of conjuncts `(spineE b).1 :: (spineE b).2` is one `Vec<Expr>` (`spine_list`);
//! a suffix `ys` of it is the vector and the index it starts at. The functions on typings that
//! `condM`, `condsM` and `policyM` take as arguments are all `condM k (rotN n)` or the identity,
//! so they are data here (`CondF`, `CondsF`). A `Nat` sum that does not fit in a `usize` is
//! `CompileErr::Overflow`.

use crate::clone::*;
use crate::comb::{and_slim, bt_not};
use crate::compiler::{add_nat, anns, occ_e};
use crate::err::CompileErr;
use crate::structure::safe_anns;
use crate::types::*;
use alloc::boxed::Box;
use alloc::rc::Rc;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The head of `leftPathE x` (`Normalize.lean:56`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(a) ==> decreases_to!(*x => *a)
))]
pub fn left_child_e(x: &Expr) -> Option<&Expr> {
    match x {
        Expr::Ite(a, _, _) => Some(a),
        Expr::And(a, _) => Some(a),
        Expr::Or(a, _) => Some(a),
        Expr::UnaryApp(_, a) => Some(a),
        Expr::BinaryApp(_, a, _) => Some(a),
        Expr::GetAttr(a, _) => Some(a),
        Expr::HasAttr(a, _) => Some(a),
        Expr::ExtHasAttr(a, _, _) => Some(a),
        Expr::Set(xs) => {
            if xs.len() > 0 {
                Some(&xs[0])
            } else {
                None
            }
        }
        Expr::Call(_, xs) => {
            if xs.len() > 0 {
                Some(&xs[0])
            } else {
                None
            }
        }
        Expr::Record(axs) => {
            if axs.len() > 0 {
                Some(&axs[0].1)
            } else {
                None
            }
        }
        Expr::Lit(_) => None,
        Expr::Var(_) => None,
    }
}

/// `worthE` (`Normalize.lean:64`).
pub fn worth_e(x: &Expr) -> bool {
    match x {
        Expr::Lit(_) => false,
        Expr::Var(_) => false,
        Expr::And(_, _) => false,
        Expr::Or(_, _) => false,
        Expr::Ite(_, _, _) => false,
        _ => true,
    }
}

/// `n + costE a`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases expr_size(*a), 1int))]
pub fn cost_plus(n: usize, a: &Expr) -> Result<usize, CompileErr> {
    match cost_e(a) {
        Ok(k) => add_nat(n, k),
        Err(r) => Err(r),
    }
}

/// `n + costE a + costE b`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases expr_size(*a) + expr_size(*b), 2int))]
pub fn cost_plus2(n: usize, a: &Expr, b: &Expr) -> Result<usize, CompileErr> {
    match cost_plus(n, a) {
        Ok(k) => cost_plus(k, b),
        Err(r) => Err(r),
    }
}

/// `costE (.getAttr a _)`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases expr_size(*a), 2int))]
pub fn cost_get_attr(a: &Expr) -> Result<usize, CompileErr> {
    match a {
        Expr::Var(RequestVar::Context) => Ok(3),
        _ => cost_plus(4, a),
    }
}

/// `costE` (`Normalize.lean:72`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases expr_size(*x), 0int))]
pub fn cost_e(x: &Expr) -> Result<usize, CompileErr> {
    match x {
        Expr::Lit(_) => Ok(1),
        Expr::Var(_) => Ok(1),
        Expr::GetAttr(a, _) => cost_get_attr(a),
        Expr::HasAttr(a, _) => cost_plus(2, a),
        Expr::ExtHasAttr(a, _, _) => cost_plus(2, a),
        Expr::Ite(a, b, c) => match cost_plus2(1, a, b) {
            Ok(k) => cost_plus(k, c),
            Err(r) => Err(r),
        },
        Expr::And(a, b) => cost_plus2(1, a, b),
        Expr::Or(a, b) => cost_plus2(1, a, b),
        Expr::BinaryApp(_, a, b) => cost_plus2(1, a, b),
        Expr::UnaryApp(_, a) => cost_plus(1, a),
        Expr::Set(xs) => match cost_e_list(xs) {
            Ok(k) => add_nat(1, k),
            Err(r) => Err(r),
        },
        Expr::Call(_, xs) => match cost_e_list(xs) {
            Ok(k) => add_nat(1, k),
            Err(r) => Err(r),
        },
        Expr::Record(axs) => match cost_e_rec(axs) {
            Ok(k) => add_nat(1, k),
            Err(r) => Err(r),
        },
    }
}

/// `costEList` (`Normalize.lean:83`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases exprs_size(xs@), 2int))]
pub fn cost_e_list(xs: &Vec<Expr>) -> Result<usize, CompileErr> {
    let mut n = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        proof! { lemma_exprs_size_index(xs@, i as int); }
        match cost_plus(n, &xs[i]) {
            Ok(k) => n = k,
            Err(r) => return Err(r),
        }
        i += 1;
    }
    Ok(n)
}

/// `costERec` (`Normalize.lean:87`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases rec_size(axs@), 2int))]
pub fn cost_e_rec(axs: &Vec<(Vec<u8>, Expr)>) -> Result<usize, CompileErr> {
    let mut n = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= axs.len(),
        decreases axs.len() - i
    ))]
    while i < axs.len() {
        proof! { lemma_rec_size_index(axs@, i as int); }
        match cost_plus(n, &axs[i].1) {
            Ok(k) => n = k,
            Err(r) => return Err(r),
        }
        i += 1;
    }
    Ok(n)
}

/// `ys.any fun z => 0 < occE s z`, `ys` the elements of `l` from `from` on.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires from <= l.len()
))]
pub fn occurs_later(s: &Expr, l: &Vec<Expr>, from: usize) -> Result<bool, CompileErr> {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= l.len(),
        decreases l.len() - i
    ))]
    while i < l.len() {
        match occ_e(s, &l[i]) {
            Ok(k) => {
                if 0 < k {
                    return Ok(true);
                }
            }
            Err(r) => return Err(r),
        }
        i += 1;
    }
    Ok(false)
}

/// The test of `candE` on one node `s`: `worthE s && 5 ≤ costE s && ys.any …`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires from <= l.len()
))]
pub fn cand_here(s: &Expr, l: &Vec<Expr>, from: usize) -> Result<bool, CompileErr> {
    if worth_e(s) {
        match cost_e(s) {
            Ok(c) => {
                if 5 <= c {
                    occurs_later(s, l, from)
                } else {
                    Ok(false)
                }
            }
            Err(r) => Err(r),
        }
    } else {
        Ok(false)
    }
}

/// `candE y ys` (`Normalize.lean:94`), `ys` the elements of `l` from `from` on: the test on
/// `y`, then on the nodes of its leftmost path.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires from <= l.len()
    decreases y
))]
pub fn cand_e(y: &Expr, l: &Vec<Expr>, from: usize) -> Result<bool, CompileErr> {
    match cand_here(y, l, from) {
        Ok(true) => Ok(true),
        Ok(false) => match left_child_e(y) {
            Some(a) => cand_e(a, l, from),
            None => Ok(false),
        },
        Err(r) => Err(r),
    }
}

/// `shareIdx` (`Normalize.lean:98`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn share_idx(l: &Vec<Expr>) -> Result<Option<usize>, CompileErr> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= l.len(),
        decreases l.len() - i
    ))]
    while i < l.len() {
        match cand_e(&l[i], l, i + 1) {
            Ok(true) => return Ok(Some(i)),
            Ok(false) => {}
            Err(r) => return Err(r),
        }
        i += 1;
    }
    Ok(None)
}

/// `(spineE b).1 :: (spineE b).2` (`spineE`, `Normalize.lean:103`): the conjuncts of the left
/// spine of `b`, the first one first.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases b))]
pub fn spine_list(b: &Expr) -> Vec<Expr> {
    match b {
        Expr::And(a, c) => {
            let mut l = spine_list(a);
            l.push(clone_expr(c));
            l
        }
        _ => {
            let mut l = Vec::new();
            l.push(clone_expr(b));
            l
        }
    }
}

/// `foldAnd l[0] l[1..hi]` (`Normalize.lean:108`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires 1 <= hi, hi <= l.len()
))]
pub fn fold_and(l: &Vec<Expr>, hi: usize) -> Expr {
    let mut acc = clone_expr(&l[0]);
    let mut j = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 1 <= j, j <= hi, hi <= l.len(),
        decreases hi - j
    ))]
    while j < hi {
        acc = Expr::And(Rc::new(acc), Rc::new(clone_expr(&l[j])));
        j += 1;
    }
    acc
}

/// `conjAny l[lo] l[lo+1..]` (`Normalize.lean:113`).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires lo < l.len()
))]
pub fn conj_any(l: &Vec<Expr>, lo: usize) -> Expr {
    let mut j = l.len() - 1;
    let mut acc = clone_expr(&l[j]);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant lo <= j, j < l.len(),
        decreases j
    ))]
    while j > lo {
        j -= 1;
        acc = Expr::And(Rc::new(clone_expr(&l[j])), Rc::new(acc));
    }
    acc
}

/// `rassocAt` (`Normalize.lean:119`).
pub fn rassoc_at(i: usize, b: &Expr) -> Expr {
    let l = spine_list(b);
    if i < l.len() {
        if i == 0 {
            conj_any(&l, 0)
        } else {
            Expr::And(Rc::new(fold_and(&l, i)), Rc::new(conj_any(&l, i)))
        }
    } else {
        clone_expr(b)
    }
}

/// `rassocBody` (`Normalize.lean:130`).
pub fn rassoc_body(b: &Expr) -> Result<Expr, CompileErr> {
    match share_idx(&spine_list(b)) {
        Ok(None) => Ok(clone_expr(b)),
        Ok(Some(i)) => Ok(rassoc_at(i, b)),
        Err(r) => Err(r),
    }
}

/// The conditions of `rassocPolicy`: `rassocBody` on each body.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rassoc_conditions(cs: &Vec<Condition>) -> Result<Vec<Condition>, CompileErr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= cs.len(),
        decreases cs.len() - i
    ))]
    while i < cs.len() {
        match rassoc_body(&cs[i].body) {
            Ok(b) => out.push(Condition {
                kind: clone_condition_kind(&cs[i].kind),
                body: b,
            }),
            Err(r) => return Err(r),
        }
        i += 1;
    }
    Ok(out)
}

/// `rassocPolicy` (`Normalize.lean:136`).
pub fn rassoc_policy(p: &Policy) -> Result<Policy, CompileErr> {
    match rassoc_conditions(&p.condition) {
        Ok(cs) => Ok(with_conditions(p, cs)),
        Err(r) => Err(r),
    }
}

/// `Merged.andSlim s1 r2` (`MergedTyping.lean:199`), with `None` for `.error ()`. (The typing
/// pass's `and_slim`, `comb.rs`, is the record `mk` builds.)
pub fn merged_and_slim(s1: &Slim, r2: Option<&Slim>) -> Option<Slim> {
    match &s1.ty {
        CedarType::Bool(BoolType::FF) => Some(clone_slim(s1)),
        CedarType::Bool(ty1) => match r2 {
            None => None,
            Some(s2) => match &s2.ty {
                CedarType::Bool(BoolType::FF) => Some(and_slim(s1, s2, BoolType::FF)),
                CedarType::Bool(BoolType::TT) => Some(and_slim(s1, s2, clone_bt(ty1))),
                CedarType::Bool(_) => Some(and_slim(s1, s2, BoolType::AnyBool)),
                _ => None,
            },
        },
        _ => None,
    }
}

/// `Merged.notSlim (.ok s)` (`MergedTyping.lean:217`), with `None` for `.error ()`.
pub fn merged_not_slim(s: &Slim) -> Option<Slim> {
    match &s.ty {
        CedarType::Bool(b) => Some(Slim {
            ty: CedarType::Bool(bt_not(b)),
            safe: s.safe,
            reads: clone_reads_opt(&s.reads),
            guards: Vec::new(),
        }),
        _ => None,
    }
}

/// `annRes` (`Normalize.lean:142`), with `None` for `.error ()`.
pub fn ann_res(a: &Ann) -> Option<&Slim> {
    match a {
        Ann::Typed(s) => Some(&**s),
        _ => None,
    }
}

/// `andAnn` (`Normalize.lean:149`).
pub fn and_ann(a: &Ann, b: &Ann) -> Ann {
    match a {
        Ann::Dead => Ann::Dead,
        Ann::Error => Ann::Error,
        Ann::Typed(s) => match merged_and_slim(s, ann_res(b)) {
            Some(r) => Ann::Typed(alloc::rc::Rc::new(r)),
            None => Ann::Error,
        },
    }
}

/// `notAnn` (`Normalize.lean:156`).
pub fn not_ann(a: &Ann) -> Ann {
    match a {
        Ann::Dead => Ann::Dead,
        Ann::Error => Ann::Error,
        Ann::Typed(s) => match merged_not_slim(s) {
            Some(r) => Ann::Typed(alloc::rc::Rc::new(r)),
            None => Ann::Error,
        },
    }
}

/// `List.zipWith andAnn a b`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn and_anns(a: &Vec<Ann>, b: &Vec<Ann>) -> Vec<Ann> {
    let mut out = Vec::with_capacity(a.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(),
        decreases a.len() - i
    ))]
    while i < a.len() && i < b.len() {
        out.push(and_ann(&a[i], &b[i]));
        i += 1;
    }
    out
}

/// `a.map notAnn`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn not_anns(a: &Vec<Ann>) -> Vec<Ann> {
    let mut out = Vec::with_capacity(a.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        out.push(not_ann(&a[i]));
        i += 1;
    }
    out
}

/// `andM` (`Normalize.lean:161`).
pub fn and_m(a: MTypedExpr, b: MTypedExpr) -> MTypedExpr {
    let an = and_anns(anns(&a), anns(&b));
    MTypedExpr::And(Box::new(a), Box::new(b), an)
}

/// `notM` (`Normalize.lean:164`).
pub fn not_m(a: MTypedExpr) -> MTypedExpr {
    let an = not_anns(anns(&a));
    MTypedExpr::UnaryApp(UnaryOp::Not, Box::new(a), an)
}

/// `rotR` (`Normalize.lean:177`).
pub fn rot_r(m: MTypedExpr) -> MTypedExpr {
    match m {
        MTypedExpr::And(x, c, an) => match *x {
            MTypedExpr::And(a, b, _) => and_m(*a, and_m(*b, *c)),
            y => MTypedExpr::And(Box::new(y), c, an),
        },
        m2 => m2,
    }
}

/// `rotN` (`Normalize.lean:182`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rot_n(n: usize, m: MTypedExpr) -> MTypedExpr {
    let mut m = m;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n,
        decreases n - i
    ))]
    while i < n {
        m = rot_r(m);
        i += 1;
    }
    m
}

/// The function `condM k (rotN n)` (`condM`, `Normalize.lean:208`) on the typing of one
/// condition; `unless` is `k = .unless`. `rassocBodyM b` and `rassocAtM i b` are `rotN` of a
/// count, the identity `rotN 0`.
pub struct CondF {
    pub unless: bool,
    pub n: usize,
}

/// The function `policyM` (`Normalize.lean:221`) applies to the typing of the conditions:
/// `condsM fs` (`Conds`), or `andR f id` (`Head`, `splitPolicyM` with two conditions or more).
pub enum CondsF {
    Conds(Vec<CondF>),
    Head(CondF),
}

/// `notR (rotN n)` (`Normalize.lean:172`).
pub fn not_r(n: usize, m: MTypedExpr) -> MTypedExpr {
    match m {
        MTypedExpr::UnaryApp(op, a, an) => match op {
            UnaryOp::Not => not_m(rot_n(n, *a)),
            op2 => MTypedExpr::UnaryApp(op2, a, an),
        },
        m2 => m2,
    }
}

/// `condM` (`Normalize.lean:208`) applied.
pub fn cond_m(f: &CondF, m: MTypedExpr) -> MTypedExpr {
    if f.unless {
        not_r(f.n, m)
    } else {
        rot_n(f.n, m)
    }
}

/// `condsM fs[i..]` (`Normalize.lean:214`) applied.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires i <= fs.len(),
    decreases fs.len() - i
))]
pub fn conds_m(fs: &Vec<CondF>, i: usize, m: MTypedExpr) -> MTypedExpr {
    if i >= fs.len() {
        m
    } else if i + 1 == fs.len() {
        cond_m(&fs[i], m)
    } else {
        match m {
            MTypedExpr::And(a, b, _) => and_m(cond_m(&fs[i], *a), conds_m(fs, i + 1, *b)),
            m2 => m2,
        }
    }
}

/// `cf` applied.
pub fn apply_conds(cf: &CondsF, m: MTypedExpr) -> MTypedExpr {
    match cf {
        CondsF::Conds(fs) => conds_m(fs, 0, m),
        CondsF::Head(f) => match m {
            MTypedExpr::And(a, b, _) => and_m(cond_m(f, *a), *b),
            m2 => m2,
        },
    }
}

/// `andR id` `d` times around `cf` applied; `policyM` (`Normalize.lean:221`) is `d = 3`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    decreases d
))]
pub fn policy_m(d: usize, cf: &CondsF, m: MTypedExpr) -> MTypedExpr {
    if d == 0 {
        apply_conds(cf, m)
    } else {
        match m {
            MTypedExpr::And(a, b, _) => and_m(*a, policy_m(d - 1, cf, *b)),
            m2 => m2,
        }
    }
}

/// `rassocCount` (`Normalize.lean:188`).
pub fn rassoc_count(i: usize, b: &Expr) -> usize {
    let n = spine_list(b).len();
    if i < n {
        let s = n - i - 1;
        if i == 0 {
            if s >= 1 { s - 1 } else { 0 }
        } else {
            s
        }
    } else {
        0
    }
}

/// The count of `rassocBodyM b` (`Normalize.lean:202`): `0` for `id`.
pub fn rassoc_body_n(b: &Expr) -> Result<usize, CompileErr> {
    match share_idx(&spine_list(b)) {
        Ok(None) => Ok(0),
        Ok(Some(i)) => Ok(rassoc_count(i, b)),
        Err(r) => Err(r),
    }
}

pub fn is_unless(k: &ConditionKind) -> bool {
    match k {
        ConditionKind::Unless => true,
        ConditionKind::When => false,
    }
}

/// `p.condition.map fun c => condM c.kind (rassocBodyM c.body)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn rassoc_cond_fs(cs: &Vec<Condition>) -> Result<Vec<CondF>, CompileErr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= cs.len(),
        decreases cs.len() - i
    ))]
    while i < cs.len() {
        match rassoc_body_n(&cs[i].body) {
            Ok(n) => out.push(CondF {
                unless: is_unless(&cs[i].kind),
                n,
            }),
            Err(r) => return Err(r),
        }
        i += 1;
    }
    Ok(out)
}

/// `rassocPolicyM` (`Normalize.lean:225`) applied.
pub fn rassoc_policy_m(p: &Policy, m: MTypedExpr) -> Result<MTypedExpr, CompileErr> {
    match rassoc_cond_fs(&p.condition) {
        Ok(fs) => Ok(policy_m(3, &CondsF::Conds(fs), m)),
        Err(r) => Err(r),
    }
}

/// `normMergedShare` (`Normalize.lean:230`).
pub fn norm_merged_share(p: &Policy, m: MTypedExpr) -> Result<(Policy, MTypedExpr), CompileErr> {
    match rassoc_policy(p) {
        Ok(q) => match rassoc_policy_m(p, m) {
            Ok(m1) => Ok((q, m1)),
            Err(r) => Err(r),
        },
        Err(r) => Err(r),
    }
}

/// `spineSafe` (`Normalize.lean:236`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases m))]
pub fn spine_safe(m: &MTypedExpr) -> Result<(usize, usize), CompileErr> {
    match m {
        MTypedExpr::And(a, _, _) => match spine_safe(a) {
            Ok(r) => match add_nat(r.0, 1) {
                Ok(k) => {
                    if safe_anns(m) {
                        Ok((k, k))
                    } else {
                        Ok((k, r.1))
                    }
                }
                Err(e) => Err(e),
            },
            Err(e) => Err(e),
        },
        _ => {
            if safe_anns(m) {
                Ok((1, 1))
            } else {
                Ok((1, 0))
            }
        }
    }
}

/// `cutIdx` (`Normalize.lean:245`); `r.2 + 2 ≤ r.1` is `2 ≤ r.1 ∧ r.2 ≤ r.1 - 2`.
pub fn cut_idx(m: &MTypedExpr) -> Result<Option<usize>, CompileErr> {
    match spine_safe(m) {
        Ok(r) => {
            if 1 <= r.1 && 2 <= r.0 && r.1 <= r.0 - 2 {
                Ok(Some(r.1))
            } else {
                Ok(None)
            }
        }
        Err(e) => Err(e),
    }
}

/// The right operand of an `&&` node.
pub fn and_right(m: &MTypedExpr) -> Option<&MTypedExpr> {
    match m {
        MTypedExpr::And(_, b, _) => Some(b),
        _ => None,
    }
}

/// The match on `p.condition` of `firstBodyM`, `n` its length and `mc` the typing of the
/// conditions.
pub fn first_body_of(n: usize, mc: &MTypedExpr) -> Option<&MTypedExpr> {
    if n == 1 {
        Some(mc)
    } else if n >= 2 {
        match mc {
            MTypedExpr::And(a, _, _) => Some(a),
            _ => None,
        }
    } else {
        None
    }
}

/// `firstBodyM` (`Normalize.lean:251`).
pub fn first_body_m<'a>(p: &Policy, m: &'a MTypedExpr) -> Option<&'a MTypedExpr> {
    match and_right(m) {
        Some(x) => match and_right(x) {
            Some(y) => match and_right(y) {
                Some(mc) => first_body_of(p.condition.len(), mc),
                None => None,
            },
            None => None,
        },
        None => None,
    }
}

/// `policyCut` (`Normalize.lean:260`).
pub fn policy_cut(p: &Policy, m: &MTypedExpr) -> Result<Option<usize>, CompileErr> {
    if p.condition.len() == 0 {
        Ok(None)
    } else {
        match &p.condition[0].kind {
            ConditionKind::When => match first_body_m(p, m) {
                Some(b) => cut_idx(b),
                None => Ok(None),
            },
            ConditionKind::Unless => Ok(None),
        }
    }
}

/// `splitPolicy` (`Normalize.lean:269`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn split_policy(k: usize, p: &Policy) -> Policy {
    let cs = &p.condition;
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= cs.len(),
        decreases cs.len() - i
    ))]
    while i < cs.len() {
        if i == 0 {
            out.push(Condition {
                kind: clone_condition_kind(&cs[0].kind),
                body: rassoc_at(k, &cs[0].body),
            });
        } else {
            out.push(clone_condition(&cs[i]));
        }
        i += 1;
    }
    with_conditions(p, out)
}

/// `splitPolicyM` (`Normalize.lean:275`) applied.
pub fn split_policy_m(k: usize, p: &Policy, m: MTypedExpr) -> MTypedExpr {
    let n = p.condition.len();
    if n == 0 {
        m
    } else {
        let f = CondF {
            unless: is_unless(&p.condition[0].kind),
            n: rassoc_count(k, &p.condition[0].body),
        };
        if n == 1 {
            let mut fs = Vec::new();
            fs.push(f);
            policy_m(3, &CondsF::Conds(fs), m)
        } else {
            policy_m(3, &CondsF::Head(f), m)
        }
    }
}

/// `normMerged` (`Normalize.lean:284`).
pub fn norm_merged(p: &Policy, m: MTypedExpr) -> Result<(Policy, MTypedExpr), CompileErr> {
    match norm_merged_share(p, m) {
        Ok((q, m1)) => match policy_cut(&q, &m1) {
            Ok(None) => Ok((q, m1)),
            Ok(Some(k)) => {
                let q2 = split_policy(k, &q);
                let m2 = split_policy_m(k, &q, m1);
                Ok((q2, m2))
            }
            Err(r) => Err(r),
        },
        Err(r) => Err(r),
    }
}

/// `ms[i]`, replaced in `ms` by a literal.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i < old(ms).len(),
    ensures final(ms).len() == old(ms).len()
))]
pub fn take_mexpr(ms: &mut Vec<MTypedExpr>, i: usize) -> MTypedExpr {
    let mut m = MTypedExpr::Lit(Prim::Bool(false), Vec::new());
    core::mem::swap(&mut ms[i], &mut m);
    m
}
