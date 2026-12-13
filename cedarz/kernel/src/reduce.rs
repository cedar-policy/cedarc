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

//! The reducer (docs/symbolic-vm-design.md §6), the counterpart of
//! `spec/CedarzSpec/Exec/Reduce.lean`: the builders [`mk_not`], [`mk_and`],
//! [`mk_or`], [`mk_ite`], [`mk_ands`] and the rules they apply, the literal of
//! a fact and the guard ([`fact_term`], [`facts_and`]), and the rewriting of a
//! term under the facts of a state ([`norm`]). The VM builds every connective
//! through these functions; the operator cases of `vm.rs` (`sym_eq`,
//! `sym_not`) call [`eq_bool_lit`] and [`neg_of`] from here.

use std::vec::Vec;

use cedarx_kernel::{CedarError, TAG_BOOL};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::index::Index;
use crate::term::{
    FALSE, Mem, Node, SOp, TRUE, Terms, as_bool, eq_args, err_code, ids_eq, intern, is_lit,
    not_arg, op_eq, tbool,
};

// Building terms (§6).

/// The operands of `x` if it is `a && b`.
pub fn and_args<I>(t: &Terms<I>, x: u32) -> Option<(u32, u32)> {
    if (x as usize) < t.nodes.len() {
        match &t.nodes[x as usize] {
            Node::And(a, b) => Some((*a, *b)),
            _ => None,
        }
    } else {
        None
    }
}

/// The operands of `x` if it is `a || b`.
pub fn or_args<I>(t: &Terms<I>, x: u32) -> Option<(u32, u32)> {
    if (x as usize) < t.nodes.len() {
        match &t.nodes[x as usize] {
            Node::Or(a, b) => Some((*a, *b)),
            _ => None,
        }
    } else {
        None
    }
}

/// The condition and branches of `x` if it is an `ite`.
pub fn ite_args<I>(t: &Terms<I>, x: u32) -> Option<(u32, u32, u32)> {
    if (x as usize) < t.nodes.len() {
        match &t.nodes[x as usize] {
            Node::Ite(c, a, b) => Some((*c, *a, *b)),
            _ => None,
        }
    } else {
        None
    }
}

/// The operand of `x` if it is the `!` operator on one operand.
pub fn app_not_arg<I>(t: &Terms<I>, x: u32) -> Option<u32> {
    if (x as usize) < t.nodes.len() {
        match &t.nodes[x as usize] {
            Node::App(SOp::Not, ts) => {
                if ts.len() == 1 {
                    Some(ts[0])
                } else {
                    None
                }
            }
            _ => None,
        }
    } else {
        None
    }
}

/// The operator, operands and error of `x` if it is a `Fails`.
pub fn fails_of<I>(t: &Terms<I>, x: u32) -> Option<(SOp, Vec<u32>, CedarError)> {
    if (x as usize) < t.nodes.len() {
        match &t.nodes[x as usize] {
            Node::Fails(o, ts, e) => Some((o.clone(), ts.clone(), *e)),
            _ => None,
        }
    } else {
        None
    }
}

/// The operators whose value is a boolean when they return (`Op.boolRes`).
pub fn op_bool_res(o: &SOp) -> bool {
    match o {
        SOp::Not
        | SOp::IsEmpty
        | SOp::IsType(_)
        | SOp::Like(_)
        | SOp::Eq
        | SOp::Lt
        | SOp::Le
        | SOp::In
        | SOp::Contains
        | SOp::ContainsAll
        | SOp::ContainsAny
        | SOp::HasTag
        | SOp::HasAttr(_)
        | SOp::Exists
        | SOp::DecLt
        | SOp::DecLe
        | SOp::DecGt
        | SOp::DecGe
        | SOp::IpV4
        | SOp::IpV6
        | SOp::IpLoopback
        | SOp::IpMulticast
        | SOp::IpRange(_) => true,
        _ => false,
    }
}

/// Terms whose value is a boolean on every input (`Term.isBool`).
pub fn is_bool<I>(t: &Terms<I>, x: u32) -> bool {
    if (x as usize) < t.nodes.len() {
        match &t.nodes[x as usize] {
            Node::Lit(c) => c.tag == TAG_BOOL,
            Node::App(o, _) => op_bool_res(o),
            Node::Fails(_, _, _) | Node::Not(_) | Node::And(_, _) | Node::Or(_, _) => true,
            _ => false,
        }
    } else {
        false
    }
}

/// `u` if `x` is its negation (`Term.negOf?`): `!u`, or `u == false` and the
/// `!` operator on a boolean `u`.
pub fn neg_of<I>(t: &Terms<I>, x: u32) -> Option<u32> {
    match not_arg(t, x) {
        Some(u) => Some(u),
        None => match eq_args(t, x) {
            Some((u, f)) => {
                if f == FALSE && is_bool(t, u) {
                    Some(u)
                } else {
                    None
                }
            }
            None => match app_not_arg(t, x) {
                Some(u) => {
                    if is_bool(t, u) {
                        Some(u)
                    } else {
                        None
                    }
                }
                None => None,
            },
        },
    }
}

fn is_some_eq(o: Option<u32>, b: u32) -> bool {
    match o {
        Some(u) => u == b,
        None => false,
    }
}

/// Exactly one of `a` and `b` holds (`compl`).
pub fn compl<I>(t: &Terms<I>, a: u32, b: u32) -> bool {
    is_some_eq(neg_of(t, a), b) || is_some_eq(neg_of(t, b), a)
}

/// `a` and `b` do not both hold (`excl`).
pub fn excl<I>(t: &Terms<I>, a: u32, b: u32) -> bool {
    if compl(t, a, b) {
        true
    } else {
        match (fails_of(t, a), fails_of(t, b)) {
            (Some((o, ts, e)), Some((p, us, f))) => {
                op_eq(&o, &p) && ids_eq(&ts, &us) && err_code(e) != err_code(f)
            }
            _ => false,
        }
    }
}

/// `x == b`, for a boolean `x`: `x` itself, or the term `x` negates (`eqBool?`).
pub fn eq_bool<I>(t: &Terms<I>, x: u32, b: bool) -> Option<u32> {
    if b {
        if is_bool(t, x) { Some(x) } else { None }
    } else {
        match neg_of(t, x) {
            Some(u) => {
                if is_bool(t, u) {
                    Some(u)
                } else {
                    None
                }
            }
            None => None,
        }
    }
}

/// `a == b`, where one side is a boolean literal (`eqBoolLit?`).
pub fn eq_bool_lit<I>(t: &Terms<I>, a: u32, b: u32) -> Option<u32> {
    match as_bool(t, b) {
        Some(c) => eq_bool(t, a, c),
        None => match as_bool(t, a) {
            Some(c) => eq_bool(t, b, c),
            None => None,
        },
    }
}

/// `b` holds wherever `a` does (`implies`).
pub fn implies<I>(t: &Terms<I>, a: u32, b: u32) -> bool {
    if a == b {
        true
    } else {
        match neg_of(t, b) {
            Some(v) => excl(t, a, v),
            None => false,
        }
    }
}

/// How far `mk_or` looks into the `and`s and `or`s of its operands
/// (`spine`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const SPINE: usize = 16;

/// The conjuncts of `x` down the right spine of its `and`s, while both sides
/// are booleans; at most [`SPINE`] levels (`conjs`).
pub fn conjs<I>(t: &Terms<I>, x: u32) -> Vec<u32> {
    let mut out = Vec::new();
    let mut cur = x;
    let mut n: usize = SPINE;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases n))]
    while n > 0 {
        match and_args(t, cur) {
            Some((l, r)) => {
                if is_bool(t, l) && is_bool(t, r) {
                    out.push(l);
                    cur = r;
                    n -= 1;
                } else {
                    n = 0;
                }
            }
            None => {
                n = 0;
            }
        }
    }
    out.push(cur);
    out
}

/// The disjuncts of `x` down the left spine of its `or`s, while both sides
/// are booleans; at most [`SPINE`] levels (`disjs`).
pub fn disjs<I>(t: &Terms<I>, x: u32) -> Vec<u32> {
    let mut out = Vec::new();
    let mut cur = x;
    let mut n: usize = SPINE;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases n))]
    while n > 0 {
        match or_args(t, cur) {
            Some((l, r)) => {
                if is_bool(t, l) && is_bool(t, r) {
                    out.push(r);
                    cur = l;
                    n -= 1;
                } else {
                    n = 0;
                }
            }
            None => {
                n = 0;
            }
        }
    }
    out.push(cur);
    out
}

/// Some element of `ds` is the complement of `b`.
pub fn any_compl<I>(t: &Terms<I>, ds: &Vec<u32>, b: u32) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases ds.len() - i))]
    while i < ds.len() {
        if compl(t, ds[i], b) {
            return true;
        }
        i += 1;
    }
    false
}

/// `xs` and `ys` agree from `j` on, and have the same length.
fn tail_eq(xs: &Vec<u32>, ys: &Vec<u32>, j: usize) -> bool {
    let mut ok = xs.len() == ys.len();
    let mut i = j;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(invariant ok ==> xs.len() == ys.len(), decreases xs.len() - i)
    )]
    while ok && i < xs.len() {
        if xs[i] != ys[i] {
            ok = false;
        }
        i += 1;
    }
    ok
}

/// `xs` without position `j`.
fn without(xs: &Vec<u32>, j: usize) -> Vec<u32> {
    let mut out = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases xs.len() - i))]
    while i < xs.len() {
        if i != j {
            out.push(xs[i]);
        }
        i += 1;
    }
    out
}

/// Two conjunctions equal but at one position, where they are complements:
/// the conjuncts without that position (`resolve`).
pub fn resolve<I>(t: &Terms<I>, xs: &Vec<u32>, ys: &Vec<u32>) -> Option<Vec<u32>> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases xs.len() - i))]
    while i < xs.len() && i < ys.len() {
        if xs[i] != ys[i] {
            if compl(t, xs[i], ys[i]) && tail_eq(xs, ys, i + 1) {
                return Some(without(xs, i));
            }
            return None;
        }
        i += 1;
    }
    None
}

/// Is `y` an element of `xs`?
fn contains_id(xs: &Vec<u32>, y: u32) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases xs.len() - i))]
    while i < xs.len() {
        if xs[i] == y {
            return true;
        }
        i += 1;
    }
    false
}

/// Is every element of `ys` an element of `xs`?
fn all_in(xs: &Vec<u32>, ys: &Vec<u32>) -> bool {
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases ys.len() - k))]
    while k < ys.len() {
        if !contains_id(xs, ys[k]) {
            return false;
        }
        k += 1;
    }
    true
}

/// `strengthen` at position `i` of `xs`, whose element is `x`.
fn strengthen_at<I>(
    t: &Terms<I>,
    xs: &Vec<u32>,
    ys: &Vec<u32>,
    i: usize,
    x: u32,
) -> Option<Vec<u32>> {
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases ys.len() - j))]
    while j < ys.len() {
        if compl(t, x, ys[j]) {
            let xr = without(xs, i);
            let yr = without(ys, j);
            if all_in(&xr, &yr) {
                return Some(xr);
            }
        }
        j += 1;
    }
    None
}

/// `xs` without an element that is the complement of an element of `ys`, when
/// the other elements of `ys` are among the others of `xs` (`strengthen`).
pub fn strengthen<I>(t: &Terms<I>, xs: &Vec<u32>, ys: &Vec<u32>) -> Option<Vec<u32>> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases xs.len() - i))]
    while i < xs.len() {
        match strengthen_at(t, xs, ys, i, xs[i]) {
            Some(r) => return Some(r),
            None => {}
        }
        i += 1;
    }
    None
}

/// The elements of `cs` that are not the complement of an element of `ds`.
pub fn filter_compl<I>(t: &Terms<I>, ds: &Vec<u32>, cs: &Vec<u32>) -> Vec<u32> {
    let mut out = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases cs.len() - i))]
    while i < cs.len() {
        if !any_compl(t, ds, cs[i]) {
            out.push(cs[i]);
        }
        i += 1;
    }
    out
}

pub fn mk_not<I: Index>(m: Mem, wk: &Vec<u8>, t: &mut Terms<I>, x: u32) -> u32 {
    match as_bool(t, x) {
        Some(b) => tbool(!b),
        None => match neg_of(t, x) {
            Some(u) => {
                if is_bool(t, u) {
                    u
                } else {
                    intern(m, wk, t, Node::Not(x))
                }
            }
            None => intern(m, wk, t, Node::Not(x)),
        },
    }
}

pub fn mk_and<I: Index>(m: Mem, wk: &Vec<u8>, t: &mut Terms<I>, a: u32, b: u32) -> u32 {
    let ba = as_bool(t, a);
    let bb = as_bool(t, b);
    match (ba, bb) {
        (Some(false), _) => FALSE,
        (_, Some(false)) => FALSE,
        (Some(true), _) => b,
        (_, Some(true)) => a,
        _ => {
            if excl(t, a, b) {
                FALSE
            } else if implies(t, a, b) {
                a
            } else {
                match and_args(t, b) {
                    Some((b1, b2)) => {
                        if excl(t, a, b1) {
                            FALSE
                        } else if implies(t, a, b1) {
                            intern(m, wk, t, Node::And(a, b2))
                        } else {
                            intern(m, wk, t, Node::And(a, b))
                        }
                    }
                    None => intern(m, wk, t, Node::And(a, b)),
                }
            }
        }
    }
}

/// The last step of `mk_or`: `a || b`, where `b` is the complement of an
/// element of `ds`, a unit or an absorber (`mkOrLast`).
pub fn mk_or_last<I: Index>(
    m: Mem,
    wk: &Vec<u8>,
    t: &mut Terms<I>,
    ds: &Vec<u32>,
    a: u32,
    b: u32,
) -> u32 {
    match as_bool(t, b) {
        Some(true) => TRUE,
        Some(false) => a,
        None => {
            if any_compl(t, ds, b) {
                TRUE
            } else {
                intern(m, wk, t, Node::Or(a, b))
            }
        }
    }
}

/// `mk_or` without factoring (`mkOr1`).
pub fn mk_or1<I: Index>(m: Mem, wk: &Vec<u8>, t: &mut Terms<I>, a: u32, b: u32) -> u32 {
    let ba = as_bool(t, a);
    let bb = as_bool(t, b);
    match (ba, bb) {
        (Some(true), _) => TRUE,
        (_, Some(true)) => TRUE,
        (Some(false), _) => b,
        (_, Some(false)) => a,
        _ => {
            let ds = disjs(t, a);
            if any_compl(t, &ds, b) {
                TRUE
            } else if implies(t, b, a) {
                a
            } else if implies(t, a, b) {
                b
            } else {
                let ca = conjs(t, a);
                let cb = conjs(t, b);
                match resolve(t, &ca, &cb) {
                    Some(cs) => mk_ands(m, wk, t, &cs),
                    None => {
                        let cb2 = filter_compl(t, &ds, &cb);
                        if cb2.len() < cb.len() {
                            let r = mk_ands(m, wk, t, &cb2);
                            mk_or_last(m, wk, t, &ds, a, r)
                        } else {
                            // `(x && y) || !y` is `!y || x`
                            let db = disjs(t, b);
                            let ca2 = filter_compl(t, &db, &ca);
                            if ca2.len() < ca.len() {
                                let r = mk_ands(m, wk, t, &ca2);
                                mk_or_last(m, wk, t, &db, b, r)
                            } else {
                                match strengthen(t, &ca, &cb) {
                                    Some(cs) => {
                                        let r = mk_ands(m, wk, t, &cs);
                                        mk_or_last(m, wk, t, &db, b, r)
                                    }
                                    None => match strengthen(t, &cb, &ca) {
                                        Some(cs) => {
                                            let r = mk_ands(m, wk, t, &cs);
                                            mk_or_last(m, wk, t, &ds, a, r)
                                        }
                                        None => intern(m, wk, t, Node::Or(a, b)),
                                    },
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

/// The elements of `xs` whose membership in `ys` is `keep` (`filterIn`).
fn filter_in(xs: &Vec<u32>, ys: &Vec<u32>, keep: bool) -> Vec<u32> {
    let mut out = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases xs.len() - i))]
    while i < xs.len() {
        if contains_id(ys, xs[i]) == keep {
            out.push(xs[i]);
        }
        i += 1;
    }
    out
}

/// `a || b`, with the conjuncts both sides share factored out (`mkOr`).
pub fn mk_or<I: Index>(m: Mem, wk: &Vec<u8>, t: &mut Terms<I>, a: u32, b: u32) -> u32 {
    match (as_bool(t, a), as_bool(t, b)) {
        (None, None) => {
            let ca = conjs(t, a);
            let cb = conjs(t, b);
            let cs = filter_in(&ca, &cb, true);
            if cs.len() == 0 {
                mk_or1(m, wk, t, a, b)
            } else {
                let ra = filter_in(&ca, &cb, false);
                let rb = filter_in(&cb, &ca, false);
                if ra.len() == 0 || rb.len() == 0 {
                    mk_ands(m, wk, t, &cs)
                } else {
                    let x = mk_ands(m, wk, t, &ra);
                    let y = mk_ands(m, wk, t, &rb);
                    let o = mk_or1(m, wk, t, x, y);
                    let c = mk_ands(m, wk, t, &cs);
                    mk_and(m, wk, t, o, c)
                }
            }
        }
        _ => mk_or1(m, wk, t, a, b),
    }
}

/// `x` where `c` is `b`: an `ite` on `c` is its branch (`iteBranch`).
pub fn ite_branch<I>(t: &Terms<I>, c: u32, b: bool, x: u32) -> u32 {
    match ite_args(t, x) {
        Some((c2, x2, y2)) => {
            if c2 == c {
                if b { x2 } else { y2 }
            } else {
                x
            }
        }
        None => x,
    }
}

pub fn mk_ite<I: Index>(m: Mem, wk: &Vec<u8>, t: &mut Terms<I>, c: u32, x: u32, y: u32) -> u32 {
    match as_bool(t, c) {
        Some(true) => x,
        Some(false) => y,
        None => {
            let x2 = ite_branch(t, c, true, x);
            let y2 = ite_branch(t, c, false, y);
            if x2 == y2 {
                x2
            } else {
                match (as_bool(t, x2), as_bool(t, y2)) {
                    (Some(true), Some(false)) => {
                        if is_bool(t, c) {
                            c
                        } else {
                            intern(m, wk, t, Node::Ite(c, x2, y2))
                        }
                    }
                    (Some(false), Some(true)) => mk_not(m, wk, t, c),
                    _ => intern(m, wk, t, Node::Ite(c, x2, y2)),
                }
            }
        }
    }
}

/// `mkAnds`: `mk_and` over the list, nested to the right; `true` for none.
pub fn mk_ands<I: Index>(m: Mem, wk: &Vec<u8>, t: &mut Terms<I>, ts: &Vec<u32>) -> u32 {
    let n = ts.len();
    if n == 0 {
        TRUE
    } else {
        let mut acc = ts[n - 1];
        let mut i: usize = n - 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i < n, n == ts.len(), decreases i))]
        while i > 0 {
            i -= 1;
            acc = mk_and(m, wk, t, ts[i], acc);
        }
        acc
    }
}

/// The literal of a fact: `t` is `true`, or `t == false`, or the term `t`
/// negates (`factTerm`).
pub fn fact_term<I: Index>(m: Mem, wk: &Vec<u8>, t: &mut Terms<I>, f: (u32, bool)) -> u32 {
    if f.1 {
        f.0
    } else {
        match eq_bool(t, f.0, false) {
            Some(u) => u,
            None => {
                let mut ts = Vec::new();
                ts.push(f.0);
                ts.push(FALSE);
                intern(m, wk, t, Node::App(SOp::Eq, ts))
            }
        }
    }
}

/// `mkAnds` of the facts, newest first, then `rest`; the facts are stored newest
/// last (`guardOf`).
pub fn facts_and<I: Index>(
    m: Mem,
    wk: &Vec<u8>,
    t: &mut Terms<I>,
    facts: &Vec<(u32, bool)>,
    rest: u32,
) -> u32 {
    let mut ts = Vec::new();
    let mut i: usize = facts.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= facts.len(), decreases i))]
    while i > 0 {
        i -= 1;
        let f = fact_term(m, wk, t, facts[i]);
        ts.push(f);
    }
    ts.push(rest);
    mk_ands(m, wk, t, &ts)
}

// Rewriting under the facts (§6, stage 1).

/// `eqLit?`: the literal `A` of a fact `x == A` or `A == x` that is true.
pub fn eq_lit<I>(t: &Terms<I>, x: u32, f: (u32, bool)) -> Option<u32> {
    if !f.1 {
        None
    } else {
        match eq_args(t, f.0) {
            Some((y, z)) => {
                if is_lit(t, z) {
                    if y == x { Some(z) } else { None }
                } else if is_lit(t, y) {
                    if z == x { Some(y) } else { None }
                } else {
                    None
                }
            }
            None => None,
        }
    }
}

/// The boolean of the newest fact on `x` (`facts.find? (·.1 == x)`).
pub fn find_fact(facts: &Vec<(u32, bool)>, x: u32) -> Option<bool> {
    let mut i: usize = facts.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= facts.len(), decreases i))]
    while i > 0 {
        i -= 1;
        if facts[i].0 == x {
            return Some(facts[i].1);
        }
    }
    None
}

/// `facts.findSome? (eqLit? x)`, newest first.
pub fn find_eq_lit<I>(t: &Terms<I>, facts: &Vec<(u32, bool)>, x: u32) -> Option<u32> {
    let mut i: usize = facts.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= facts.len(), decreases i))]
    while i > 0 {
        i -= 1;
        match eq_lit(t, x, facts[i]) {
            Some(a) => {
                return Some(a);
            }
            None => {}
        }
    }
    None
}

/// `norm`: a term with a fact is that fact's boolean; `!c` with a fact on
/// `c` its negation; a term with a fact `x == A` is `A`.
pub fn norm<I>(t: &Terms<I>, facts: &Vec<(u32, bool)>, x: u32) -> u32 {
    if is_lit(t, x) {
        x
    } else {
        match find_fact(facts, x) {
            Some(b) => tbool(b),
            None => match not_arg(t, x) {
                Some(c) => match find_fact(facts, c) {
                    Some(b) => tbool(!b),
                    None => x,
                },
                None => match find_eq_lit(t, facts, x) {
                    Some(a) => a,
                    None => x,
                },
            },
        }
    }
}
