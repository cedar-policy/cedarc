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

//! The symbolic VM (docs/symbolic-vm-design.md §4–§8), the counterpart of
//! `spec/CedarzSpec/Exec/VM.lean`. The functions have the names of the Lean
//! ones, and the same cases in the same order.
//!
//! Representation:
//!
//! - The Lean lists whose head is the newest element (the facts, the stack)
//!   are `Vec`s whose last element is the newest.
//! - An operator's operands stay on the stack until its result is pushed, as
//!   in Lean, where `finishOp` keeps `s` whole and pushes onto `rest`: a
//!   raise sees the whole stack. `push` takes the height of `rest`.
//! - A function that gives a list of successors (`List Succ`) appends them
//!   to `out`, in order.
//! - The worklist (a list ordered by pc, states of one pc in insertion order)
//!   is a `Vec` of (pc, states) by decreasing pc: the smallest pc is last.

use std::vec::Vec;

use cedarx_kernel::exec::{cbool, cell_from, cnum, cref, err_status};
use cedarx_kernel::{
    CedarError, Cell, MkRec, Op, Program, TAG_BOOL, TAG_DEC, TAG_DT, TAG_DUR, TAG_REC, TAG_SET,
    TAG_UID, Var, count, off, rec_field, seg, set_elem, str_view, tag_at, uid_key, uid_ty,
};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::fold::{Folded, build_record, build_set, fold, mkrec_ok};
use crate::index::Index;
use crate::input::{
    PRequest, PStore, Table, attr_t, copy_bytes, entity_of, exists_t, find_field, has_attr_t,
    has_tag_t, in_k, in_t, str_of, tag_t, ty_by, uid_cell_key,
};
use crate::reduce::{
    eq_bool_lit, facts_and, is_bool, ite_args, mk_and, mk_ite, mk_not, mk_or, neg_of, norm,
};
use crate::term::{
    FALSE, Mem, Node, SOp, TRUE, Terms, as_bool, as_lit, ids_eq, intern, lit, one, op_errors,
    rec_node, tbool, tint, two, uidh_ty, vbytes_eq,
};

/// A state of the symbolic VM (`SState`).
#[derive(Clone)]
pub struct SState {
    pub pc: usize,
    /// Newest last.
    pub facts: Vec<(u32, bool)>,
    pub rest: u32,
    /// Top last.
    pub stack: Vec<u32>,
    pub res: Vec<u32>,
    /// The handler's target and the stack height it was installed at.
    pub hnd: Option<(usize, usize)>,
    pub err: u32,
}

/// The outcome of a leaf (`SOut`).
#[derive(Clone)]
pub enum SOut {
    /// `haltpg`: the result slots.
    Done(Vec<u32>),
    /// An uncaught error.
    Err(CedarError),
    /// `retval`.
    Ok(u32),
}

#[derive(Clone)]
pub struct Leaf {
    pub guard: u32,
    pub out: SOut,
}

/// What one step of a state gives (`Succ`). `Drop` is a state that faults,
/// which a well-typed input never reaches.
pub enum Succ {
    Next(SState),
    Leaf(Leaf),
    Drop,
}

/// The result of an operator on terms (`OpRes`).
pub enum OpRes {
    Val(u32),
    /// The value unless one of the conditions holds, each with its error,
    /// tried in order.
    Split(u32, Vec<(u32, CedarError)>),
    Err(CedarError),
    Fault,
}

/// The ways a fork goes (`branch` without its continuation): a fault, one
/// known value, or both values, `true` first.
pub enum Fork {
    Drop,
    One(SState, bool),
    Two(SState, SState),
}

/// The read-only context of a run (`Ctx`). Passed by value: Aeneas does not
/// translate a loop that holds a shared borrow of a struct of borrows.
pub struct Ctx<'a, I> {
    pub prog: &'a Program,
    pub m: Mem<'a>,
    pub store: &'a PStore<I>,
    pub req: PRequest,
}

impl<'a, I> Clone for Ctx<'a, I> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<'a, I> Copy for Ctx<'a, I> {}

/// The data a run adds to: the terms and the working arena. `oom` is set
/// when the working arena is full; the run then fails.
pub struct Mach<I> {
    pub t: Terms<I>,
    pub wk: Vec<u8>,
    pub oom: bool,
}

/// Statistics of a run.
#[derive(Clone, Copy)]
pub struct Stats {
    pub steps: u64,
    pub merges: u64,
    pub drops: u64,
    pub max_live: u64,
}

/// A finished run: its leaves (`None` when the fuel ran out or the arenas
/// filled), and the terms and working arena they refer to.
pub struct Run<I> {
    pub terms: Terms<I>,
    pub wk: Vec<u8>,
    pub leaves: Option<Vec<Leaf>>,
    pub stats: Stats,
    /// The working arena (`oom`) or the term arena (`full`) overflowed.
    pub oom: bool,
    pub full: bool,
}

fn inc(n: u64) -> u64 {
    if n < u64::MAX { n + 1 } else { n }
}

fn next_pc(pc: usize) -> usize {
    if pc < usize::MAX { pc + 1 } else { pc }
}

fn mk<I: Index>(c: Ctx<I>, x: &mut Mach<I>, n: Node) -> u32 {
    intern(c.m, &x.wk, &mut x.t, n)
}

fn mk_lit<I: Index>(c: Ctx<I>, x: &mut Mach<I>, cell: Cell) -> u32 {
    lit(c.m, &x.wk, &mut x.t, cell)
}

fn app<I: Index>(c: Ctx<I>, x: &mut Mach<I>, o: SOp, ts: Vec<u32>) -> u32 {
    mk(c, x, Node::App(o, ts))
}

/// The guard of a state, as one term (`SState.guard`).
fn guard<I: Index>(c: Ctx<I>, x: &mut Mach<I>, s: &SState) -> u32 {
    facts_and(c.m, &x.wk, &mut x.t, &s.facts, s.rest)
}

// Operators on terms.

/// Fold an operator on literals (`fold`).
fn fold_op<I: Index>(c: Ctx<I>, x: &mut Mach<I>, o: &SOp, cs: &Vec<Cell>) -> OpRes {
    match fold(c.m, &x.wk, o, cs) {
        Folded::Val(v) => OpRes::Val(mk_lit(c, x, v)),
        Folded::Err(e) => OpRes::Err(e),
        Folded::Fault => OpRes::Fault,
        Folded::Oom => {
            x.oom = true;
            OpRes::Fault
        }
    }
}

/// The term, and one condition per error of the operator (`generic`).
fn generic<I: Index>(c: Ctx<I>, x: &mut Mach<I>, o: SOp, ts: Vec<u32>) -> OpRes {
    let (n, e1, e2) = op_errors(&o);
    let v = app(c, x, o.clone(), ts.clone());
    if n == 0 {
        OpRes::Val(v)
    } else {
        let mut conds = Vec::new();
        let f1 = mk(c, x, Node::Fails(o.clone(), ts.clone(), e1));
        conds.push((f1, e1));
        if n == 2 {
            let f2 = mk(c, x, Node::Fails(o, ts, e2));
            conds.push((f2, e2));
        }
        OpRes::Split(v, conds)
    }
}

/// The literal cells of `ts`, if they are all literals (`Term.lits?`).
fn lits<I>(t: &Terms<I>, ts: &Vec<u32>) -> Option<Vec<Cell>> {
    let mut cs = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases ts.len() - i))]
    while i < ts.len() {
        match as_lit(t, ts[i]) {
            Some(cell) => cs.push(cell),
            None => {
                return None;
            }
        }
        i += 1;
    }
    Some(cs)
}

/// A pure operator: folded on literals, a term otherwise (`pureOp`).
fn pure_op<I: Index>(c: Ctx<I>, x: &mut Mach<I>, o: SOp, ts: Vec<u32>) -> OpRes {
    match lits(&x.t, &ts) {
        Some(cs) => fold_op(c, x, &o, &cs),
        None => generic(c, x, o, ts),
    }
}

/// The fields of the record literal at `a`, as terms.
fn lit_fields<I: Index>(c: Ctx<I>, x: &mut Mach<I>, a: u32) -> Vec<(Vec<u8>, u32)> {
    let n = count(seg(c.m.st, c.m.rq, c.m.li, &x.wk, a), off(a));
    let mut fs = Vec::new();
    let mut i: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases n - i))]
    while i < n {
        let (k, v) = rec_field(seg(c.m.st, c.m.rq, c.m.li, &x.wk, a), off(a), i);
        let ks = seg(c.m.st, c.m.rq, c.m.li, &x.wk, k);
        let (p, kn) = str_view(ks, off(k));
        let key = copy_bytes(ks, p, kn);
        let cell = cell_from(c.m.st, c.m.rq, c.m.li, &x.wk, v);
        let vt = mk_lit(c, x, cell);
        fs.push((key, vt));
        i += 1;
    }
    fs
}

/// The fields a term is known to have, and whether it may have others: a
/// record literal, a `Record` or an `Orec` (`fieldsOf?`).
fn fields_of<I: Index>(c: Ctx<I>, x: &mut Mach<I>, t: u32) -> Option<(Vec<(Vec<u8>, u32)>, bool)> {
    match as_lit(&x.t, t) {
        Some(cell) => {
            if cell.tag == TAG_REC {
                Some((lit_fields(c, x, cell.pay as u32), false))
            } else {
                None
            }
        }
        None => rec_node(&x.t, t),
    }
}

// The reads of a UID of known type and unknown eid (`uidh`), from the schema
// the store carries.

/// `t has a`: `exists t` for a required attribute, `false` for one the type
/// does not declare (`uidhHas?`).
fn uidh_has<I: Index>(c: Ctx<I>, x: &mut Mach<I>, t: u32, a: &Vec<u8>) -> Option<u32> {
    match uidh_ty(&x.t, t) {
        Some(ty) => match ty_by(c.store, &ty, Table::Attrs, a) {
            Some(b) => {
                if b {
                    Some(app(c, x, SOp::Exists, one(t)))
                } else {
                    Some(FALSE)
                }
            }
            None => None,
        },
        None => None,
    }
}

/// `t.hasTag(k)`: `false` for a type without tags (`uidhTag?`).
fn uidh_tag<I: Index>(c: Ctx<I>, x: &Mach<I>, t: u32) -> Option<u32> {
    match uidh_ty(&x.t, t) {
        // A tag read does not look at the name.
        Some(ty) => match ty_by(c.store, &ty, Table::Tags, &ty) {
            Some(b) => {
                if b {
                    None
                } else {
                    Some(FALSE)
                }
            }
            None => None,
        },
        None => None,
    }
}

/// `t in w`, for the UID literal `w` (its cell `cw`), when `w`'s type is not
/// an allowed ancestor type: `t == w` if it is `t`'s type, else `false`
/// (`uidhIn?`).
fn uidh_in<I: Index>(c: Ctx<I>, x: &mut Mach<I>, t: u32, w: u32, cw: Cell) -> Option<u32> {
    match uidh_ty(&x.t, t) {
        Some(ty) => {
            let kv = uid_cell_key(c.m, &x.wk, cw);
            match ty_by(c.store, &ty, Table::Anc, &kv) {
                Some(b) => {
                    if b {
                        None
                    } else {
                        match uid_lit_ty(c, x, w) {
                            Some(vty) => {
                                if vbytes_eq(&ty, &vty) {
                                    Some(app(c, x, SOp::Eq, two(t, w)))
                                } else {
                                    Some(FALSE)
                                }
                            }
                            None => None,
                        }
                    }
                }
                None => None,
            }
        }
        None => None,
    }
}

/// `t.a`: it raises `EntityDoesNotExist` where `t` does not exist, and for an
/// attribute the type does not declare, `AttrDoesNotExist` where it does
/// (`uidhGet?`).
fn uidh_get<I: Index>(c: Ctx<I>, x: &mut Mach<I>, t: u32, a: &Vec<u8>) -> Option<OpRes> {
    match uidh_ty(&x.t, t) {
        Some(ty) => match ty_by(c.store, &ty, Table::Attrs, a) {
            Some(b) => {
                let ex = app(c, x, SOp::Exists, one(t));
                let nex = mk_not(c.m, &x.wk, &mut x.t, ex);
                let v = app(c, x, SOp::GetAttr(a.clone()), one(t));
                let mut conds = Vec::new();
                conds.push((nex, CedarError::EntityDoesNotExist));
                if !b {
                    conds.push((TRUE, CedarError::AttrDoesNotExist));
                }
                Some(OpRes::Split(v, conds))
            }
            None => None,
        },
        None => None,
    }
}

/// `t has a`, without error (`hasT`).
fn has_t<I: Index>(c: Ctx<I>, x: &mut Mach<I>, t: u32, a: &Vec<u8>) -> u32 {
    match entity_of(c.m, &x.wk, &x.t, t) {
        Some(k) => has_attr_t(c.m, &x.wk, &mut x.t, c.store, &k, t, a),
        None => match fields_of(c, x, t) {
            Some((fs, open)) => {
                if crate::input::has_field(&fs, a) {
                    TRUE
                } else if open {
                    app(c, x, SOp::HasAttr(a.clone()), one(t))
                } else {
                    FALSE
                }
            }
            None => match uidh_has(c, x, t, a) {
                Some(h) => h,
                None => app(c, x, SOp::HasAttr(a.clone()), one(t)),
            },
        },
    }
}

/// `t.a`, read where `t has a` (`attrT`).
fn attr_tt<I: Index>(c: Ctx<I>, x: &mut Mach<I>, t: u32, a: &Vec<u8>) -> u32 {
    match entity_of(c.m, &x.wk, &x.t, t) {
        Some(k) => attr_t(c.m, &x.wk, &mut x.t, c.store, &k, t, a),
        None => {
            let found = match fields_of(c, x, t) {
                Some((fs, _)) => find_field(&fs, a),
                None => None,
            };
            match found {
                Some(v) => v,
                None => app(c, x, SOp::GetAttr(a.clone()), one(t)),
            }
        }
    }
}

/// How deep the reads look into an `ite` of records (`iteDepth`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const ITE_DEPTH: usize = 8;

/// `t` is a tree of `ite`s, at most `n` deep, whose leaves have known fields
/// (`recTree`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases n))]
fn rec_tree<I: Index>(c: Ctx<I>, x: &mut Mach<I>, n: usize, t: u32) -> bool {
    if n > 0 {
        match ite_args(&x.t, t) {
            Some((_, p, q)) => {
                if rec_tree(c, x, n - 1, p) {
                    rec_tree(c, x, n - 1, q)
                } else {
                    false
                }
            }
            None => match fields_of(c, x, t) {
                Some(_) => true,
                None => false,
            },
        }
    } else {
        match fields_of(c, x, t) {
            Some(_) => true,
            None => false,
        }
    }
}

/// `t has a` on a tree of records: the `ite` of the leaves' answers
/// (`hasTree`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases n))]
fn has_tree<I: Index>(c: Ctx<I>, x: &mut Mach<I>, a: &Vec<u8>, n: usize, t: u32) -> u32 {
    if n > 0 {
        match ite_args(&x.t, t) {
            Some((k, p, q)) => {
                let hp = has_tree(c, x, a, n - 1, p);
                let hq = has_tree(c, x, a, n - 1, q);
                mk_ite(c.m, &x.wk, &mut x.t, k, hp, hq)
            }
            None => has_t(c, x, t, a),
        }
    } else {
        has_t(c, x, t, a)
    }
}

/// `t.a` on a tree of records, read where `t has a` (`attrTree`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases n))]
fn attr_tree<I: Index>(c: Ctx<I>, x: &mut Mach<I>, a: &Vec<u8>, n: usize, t: u32) -> u32 {
    if n > 0 {
        match ite_args(&x.t, t) {
            Some((k, p, q)) => {
                let vp = attr_tree(c, x, a, n - 1, p);
                let vq = attr_tree(c, x, a, n - 1, q);
                mk_ite(c.m, &x.wk, &mut x.t, k, vp, vq)
            }
            None => attr_tt(c, x, t, a),
        }
    } else {
        attr_tt(c, x, t, a)
    }
}

/// `t has a.b.c` from `chain[i]` (`hasChainT`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases chain.len() - i))]
fn has_chain_t<I: Index>(
    c: Ctx<I>,
    x: &mut Mach<I>,
    t: u32,
    chain: &Vec<Vec<u8>>,
    i: usize,
) -> u32 {
    if i >= chain.len() {
        TRUE
    } else {
        let h = has_tree(c, x, &chain[i], ITE_DEPTH, t);
        let v = attr_tree(c, x, &chain[i], ITE_DEPTH, t);
        let r = has_chain_t(c, x, v, chain, i + 1);
        mk_and(c.m, &x.wk, &mut x.t, h, r)
    }
}

/// One step of `inSetK`: `u in v` is `r`, and `k` is what the other
/// elements give.
fn in_set_step(r: Option<bool>, k: Option<bool>) -> Option<bool> {
    match (r, k) {
        (Some(true), _) => Some(true),
        (_, Some(true)) => Some(true),
        (Some(false), k) => k,
        (None, _) => None,
    }
}

/// `inSetK` on the set literal at `a`, for the UID with key `k`: `None` if
/// an element is not a UID. The elements are walked in their order in
/// memory; the answer does not depend on it.
fn in_set_k<I: Index>(c: Ctx<I>, x: &Mach<I>, k: &Vec<u8>, a: u32) -> Option<Option<bool>> {
    let s = seg(c.m.st, c.m.rq, c.m.li, &x.wk, a);
    let o = off(a);
    let n = count(s, o);
    let mut acc: Option<bool> = Some(false);
    let mut i: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant o < cedarx_kernel::SEG_MAX, decreases n - i))]
    while i < n {
        let e = set_elem(s, o, i);
        let se = seg(c.m.st, c.m.rq, c.m.li, &x.wk, e);
        let oe = off(e);
        if tag_at(se, oe) != TAG_UID {
            return None;
        }
        let (p, kn) = uid_key(se, oe);
        let kv = copy_bytes(se, p, kn);
        acc = in_set_step(in_k(c.store, k, &kv), acc);
        i += 1;
    }
    Some(acc)
}

fn sym_exists<I: Index>(c: Ctx<I>, x: &mut Mach<I>, ts: Vec<u32>) -> OpRes {
    let k = if ts.len() == 1 {
        entity_of(c.m, &x.wk, &x.t, ts[0])
    } else {
        None
    };
    match k {
        Some(k) => OpRes::Val(exists_t(c.m, &x.wk, &mut x.t, c.store, &k, ts[0])),
        None => generic(c, x, SOp::Exists, ts),
    }
}

fn sym_has_attr<I: Index>(c: Ctx<I>, x: &mut Mach<I>, a: &Vec<u8>, ts: Vec<u32>) -> OpRes {
    if ts.len() == 1 {
        let t = ts[0];
        match entity_of(c.m, &x.wk, &x.t, t) {
            Some(k) => OpRes::Val(has_attr_t(c.m, &x.wk, &mut x.t, c.store, &k, t, a)),
            None => match as_lit(&x.t, t) {
                Some(cell) => {
                    let mut cs = Vec::new();
                    cs.push(cell);
                    fold_op(c, x, &SOp::HasAttr(a.clone()), &cs)
                }
                None => match rec_node(&x.t, t) {
                    Some(_) => OpRes::Val(has_t(c, x, t, a)),
                    None => {
                        if rec_tree(c, x, ITE_DEPTH, t) {
                            OpRes::Val(has_tree(c, x, a, ITE_DEPTH, t))
                        } else {
                            match uidh_has(c, x, t, a) {
                                Some(h) => OpRes::Val(h),
                                None => generic(c, x, SOp::HasAttr(a.clone()), ts),
                            }
                        }
                    }
                },
            },
        }
    } else {
        generic(c, x, SOp::HasAttr(a.clone()), ts)
    }
}

fn sym_get_attr<I: Index>(c: Ctx<I>, x: &mut Mach<I>, a: &Vec<u8>, ts: Vec<u32>) -> OpRes {
    if ts.len() == 1 {
        let t = ts[0];
        match entity_of(c.m, &x.wk, &x.t, t) {
            Some(k) => {
                let v = attr_t(c.m, &x.wk, &mut x.t, c.store, &k, t, a);
                let ex = exists_t(c.m, &x.wk, &mut x.t, c.store, &k, t);
                let nex = mk_not(c.m, &x.wk, &mut x.t, ex);
                let has = has_attr_t(c.m, &x.wk, &mut x.t, c.store, &k, t, a);
                let nhas = mk_not(c.m, &x.wk, &mut x.t, has);
                let mut conds = Vec::new();
                conds.push((nex, CedarError::EntityDoesNotExist));
                conds.push((nhas, CedarError::AttrDoesNotExist));
                OpRes::Split(v, conds)
            }
            None => match as_lit(&x.t, t) {
                Some(cell) => {
                    let mut cs = Vec::new();
                    cs.push(cell);
                    fold_op(c, x, &SOp::GetAttr(a.clone()), &cs)
                }
                None => match rec_node(&x.t, t) {
                    Some((fs, open)) => match find_field(&fs, a) {
                        Some(v) => OpRes::Val(v),
                        None => {
                            if open {
                                let v = app(c, x, SOp::GetAttr(a.clone()), one(t));
                                let e = CedarError::AttrDoesNotExist;
                                let f = mk(c, x, Node::Fails(SOp::GetAttr(a.clone()), one(t), e));
                                let mut conds = Vec::new();
                                conds.push((f, e));
                                OpRes::Split(v, conds)
                            } else {
                                OpRes::Err(CedarError::AttrDoesNotExist)
                            }
                        }
                    },
                    None => {
                        if rec_tree(c, x, ITE_DEPTH, t) {
                            let h = has_tree(c, x, a, ITE_DEPTH, t);
                            match as_bool(&x.t, h) {
                                Some(b) => {
                                    if b {
                                        OpRes::Val(attr_tree(c, x, a, ITE_DEPTH, t))
                                    } else {
                                        OpRes::Err(CedarError::AttrDoesNotExist)
                                    }
                                }
                                None => {
                                    let v = attr_tree(c, x, a, ITE_DEPTH, t);
                                    let nh = mk_not(c.m, &x.wk, &mut x.t, h);
                                    let mut conds = Vec::new();
                                    conds.push((nh, CedarError::AttrDoesNotExist));
                                    OpRes::Split(v, conds)
                                }
                            }
                        } else {
                            match uidh_get(c, x, t, a) {
                                Some(r) => r,
                                None => generic(c, x, SOp::GetAttr(a.clone()), ts),
                            }
                        }
                    }
                },
            },
        }
    } else {
        generic(c, x, SOp::GetAttr(a.clone()), ts)
    }
}

/// The entity key of `ts[0]` and the string of `ts[1]`, for the tag reads.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r is Some ==> ts.len() == 2))]
fn tag_args<I>(c: Ctx<I>, x: &Mach<I>, ts: &Vec<u32>) -> Option<(Vec<u8>, Vec<u8>)> {
    if ts.len() == 2 {
        match (
            entity_of(c.m, &x.wk, &x.t, ts[0]),
            str_of(c.m, &x.wk, &x.t, ts[1]),
        ) {
            (Some(k), Some(s)) => Some((k, s)),
            _ => None,
        }
    } else {
        None
    }
}

fn sym_has_tag<I: Index>(c: Ctx<I>, x: &mut Mach<I>, ts: Vec<u32>) -> OpRes {
    match tag_args(c, x, &ts) {
        Some((k, s)) => OpRes::Val(has_tag_t(
            c.m, &x.wk, &mut x.t, c.store, &k, ts[0], &s, ts[1],
        )),
        None => {
            let r = if ts.len() == 2 {
                uidh_tag(c, x, ts[0])
            } else {
                None
            };
            match r {
                Some(h) => OpRes::Val(h),
                None => generic(c, x, SOp::HasTag, ts),
            }
        }
    }
}

fn sym_get_tag<I: Index>(c: Ctx<I>, x: &mut Mach<I>, ts: Vec<u32>) -> OpRes {
    match tag_args(c, x, &ts) {
        Some((k, s)) => {
            let (t, kt) = (ts[0], ts[1]);
            let v = tag_t(c.m, &x.wk, &mut x.t, c.store, &k, t, &s, kt);
            let ex = exists_t(c.m, &x.wk, &mut x.t, c.store, &k, t);
            let nex = mk_not(c.m, &x.wk, &mut x.t, ex);
            let has = has_tag_t(c.m, &x.wk, &mut x.t, c.store, &k, t, &s, kt);
            let nhas = mk_not(c.m, &x.wk, &mut x.t, has);
            let mut conds = Vec::new();
            conds.push((nex, CedarError::EntityDoesNotExist));
            conds.push((nhas, CedarError::TagDoesNotExist));
            OpRes::Split(v, conds)
        }
        None => generic(c, x, SOp::GetTag, ts),
    }
}

fn sym_in<I: Index>(c: Ctx<I>, x: &mut Mach<I>, ts: Vec<u32>) -> OpRes {
    let args = if ts.len() == 2 {
        match (entity_of(c.m, &x.wk, &x.t, ts[0]), as_lit(&x.t, ts[1])) {
            (Some(k), Some(cw)) => Some((k, cw)),
            _ => None,
        }
    } else {
        None
    };
    match args {
        Some((k, cw)) => {
            if cw.tag == TAG_UID {
                let kv = uid_cell_key(c.m, &x.wk, cw);
                OpRes::Val(in_t(c.m, &x.wk, &mut x.t, c.store, &k, ts[0], &kv, ts[1]))
            } else if cw.tag == TAG_SET {
                match in_set_k(c, x, &k, cw.pay as u32) {
                    Some(Some(b)) => OpRes::Val(tbool(b)),
                    Some(None) => generic(c, x, SOp::In, ts),
                    None => OpRes::Fault,
                }
            } else {
                generic(c, x, SOp::In, ts)
            }
        }
        None => {
            let r = if ts.len() == 2 {
                match as_lit(&x.t, ts[1]) {
                    Some(cw) => {
                        if cw.tag == TAG_UID {
                            uidh_in(c, x, ts[0], ts[1], cw)
                        } else {
                            None
                        }
                    }
                    None => None,
                }
            } else {
                None
            };
            match r {
                Some(v) => OpRes::Val(v),
                None => generic(c, x, SOp::In, ts),
            }
        }
    }
}

/// `istype` on a UID of known type (`symIsType`).
fn sym_is_type<I: Index>(c: Ctx<I>, x: &mut Mach<I>, ty: &Vec<u8>, ts: Vec<u32>) -> OpRes {
    let known = if ts.len() == 1 {
        uidh_ty(&x.t, ts[0])
    } else {
        None
    };
    match known {
        Some(u) => OpRes::Val(tbool(vbytes_eq(&u, ty))),
        None => pure_op(c, x, SOp::IsType(ty.clone()), ts),
    }
}

/// The type bytes of `t` if it is a UID literal.
fn uid_lit_ty<I>(c: Ctx<I>, x: &Mach<I>, t: u32) -> Option<Vec<u8>> {
    match as_lit(&x.t, t) {
        Some(cell) => {
            if cell.tag == TAG_UID {
                let a = cell.pay as u32;
                let s = seg(c.m.st, c.m.rq, c.m.li, &x.wk, a);
                let (p, n) = uid_ty(s, off(a));
                Some(copy_bytes(s, p, n))
            } else {
                None
            }
        }
        None => None,
    }
}

/// Do two types differ: `Some(true)`, `Some(false)`; `None` when the case
/// of `symEq` does not apply.
fn types_differ<I>(c: Ctx<I>, x: &Mach<I>, a: u32, b: u32) -> Option<bool> {
    match (uidh_ty(&x.t, a), uidh_ty(&x.t, b)) {
        (Some(p), Some(q)) => Some(!vbytes_eq(&p, &q)),
        (Some(p), None) => match uid_lit_ty(c, x, b) {
            Some(q) => Some(!vbytes_eq(&p, &q)),
            None => None,
        },
        (None, Some(q)) => match uid_lit_ty(c, x, a) {
            Some(p) => Some(!vbytes_eq(&p, &q)),
            None => None,
        },
        (None, None) => None,
    }
}

/// `==`: equal terms, a boolean and a boolean literal, and UIDs of different
/// known types (`symEq`).
fn sym_eq<I: Index>(c: Ctx<I>, x: &mut Mach<I>, ts: Vec<u32>) -> OpRes {
    if ts.len() == 2 {
        let (a, b) = (ts[0], ts[1]);
        if a == b {
            OpRes::Val(TRUE)
        } else {
            match eq_bool_lit(&x.t, a, b) {
                Some(u) => OpRes::Val(u),
                None => match types_differ(c, x, a, b) {
                    Some(true) => OpRes::Val(FALSE),
                    Some(false) => generic(c, x, SOp::Eq, ts),
                    None => pure_op(c, x, SOp::Eq, ts),
                },
            }
        }
    } else {
        pure_op(c, x, SOp::Eq, ts)
    }
}

/// `!`: the operand of a negation, when it is a boolean (`symNot`).
fn sym_not<I: Index>(c: Ctx<I>, x: &mut Mach<I>, ts: Vec<u32>) -> OpRes {
    if ts.len() == 1 {
        match neg_of(&x.t, ts[0]) {
            Some(u) => {
                if is_bool(&x.t, u) {
                    OpRes::Val(u)
                } else {
                    pure_op(c, x, SOp::Not, ts)
                }
            }
            None => pure_op(c, x, SOp::Not, ts),
        }
    } else {
        pure_op(c, x, SOp::Not, ts)
    }
}

/// An operator on terms, operands in evaluation order and normalized
/// (`symOp`).
fn sym_op<I: Index>(c: Ctx<I>, x: &mut Mach<I>, o: SOp, ts: Vec<u32>) -> OpRes {
    match o {
        SOp::Exists => sym_exists(c, x, ts),
        SOp::HasAttr(a) => sym_has_attr(c, x, &a, ts),
        SOp::GetAttr(a) => sym_get_attr(c, x, &a, ts),
        SOp::HasTag => sym_has_tag(c, x, ts),
        SOp::GetTag => sym_get_tag(c, x, ts),
        SOp::In => sym_in(c, x, ts),
        SOp::IsType(ty) => sym_is_type(c, x, &ty, ts),
        SOp::Eq => sym_eq(c, x, ts),
        SOp::Not => sym_not(c, x, ts),
        o => pure_op(c, x, o, ts),
    }
}

/// `a == b` as a term: `symEq`'s value where it gives one, else the
/// operator (`eqT`).
fn eq_t<I: Index>(c: Ctx<I>, x: &mut Mach<I>, a: u32, b: u32) -> u32 {
    match sym_eq(c, x, two(a, b)) {
        OpRes::Val(t) => t,
        _ => app(c, x, SOp::Eq, two(a, b)),
    }
}

// Steps.

fn status<I: Index>(c: Ctx<I>, x: &mut Mach<I>, e: CedarError) -> u32 {
    tint(c.m, &x.wk, &mut x.t, err_status(e) as i64)
}

/// The Cedar error `e` raised at `s` (`raise`).
fn raise<I: Index>(c: Ctx<I>, x: &mut Mach<I>, s: SState, e: CedarError) -> Succ {
    match s.hnd {
        Some((t, h)) => {
            if h <= s.stack.len() {
                let mut s2 = s;
                s2.pc = t;
                s2.stack.truncate(h);
                s2.hnd = None;
                s2.err = status(c, x, e);
                Succ::Next(s2)
            } else {
                Succ::Drop
            }
        }
        None => {
            let g = guard(c, x, &s);
            Succ::Leaf(Leaf {
                guard: g,
                out: SOut::Err(e),
            })
        }
    }
}

/// Fork `s` on the boolean `cond` (`branch`): each value it may have, with
/// the fact added.
fn branch<I: Index>(x: &Mach<I>, s: SState, cond: u32) -> Fork {
    let cn = norm(&x.t, &s.facts, cond);
    match as_lit(&x.t, cn) {
        Some(cell) => {
            if cell.tag == TAG_BOOL {
                Fork::One(s, cell.pay != 0)
            } else {
                Fork::Drop
            }
        }
        None => {
            let mut st = s.clone();
            st.facts.push((cn, true));
            let mut sf = s;
            sf.facts.push((cn, false));
            Fork::Two(st, sf)
        }
    }
}

/// Push `t` onto the bottom `keep` cells of the stack and fall through
/// (`push s rest t`, with `rest` the bottom `keep` cells).
fn push<I>(x: &Mach<I>, s: SState, keep: usize, t: u32) -> Succ {
    let v = norm(&x.t, &s.facts, t);
    let mut s2 = s;
    s2.pc = next_pc(s2.pc);
    s2.stack.truncate(keep);
    s2.stack.push(v);
    Succ::Next(s2)
}

/// Finish an operator (`finishOp`): raise on each error condition that may
/// hold, in order, and push the value where none does. `s` still has the
/// operands; `keep` is the height without them.
fn finish_op<I: Index>(
    c: Ctx<I>,
    x: &mut Mach<I>,
    s: SState,
    keep: usize,
    r: OpRes,
    out: &mut Vec<Succ>,
) {
    match r {
        OpRes::Val(t) => out.push(push(x, s, keep, t)),
        OpRes::Err(e) => out.push(raise(c, x, s, e)),
        OpRes::Fault => out.push(Succ::Drop),
        OpRes::Split(t, errs) => finish_go(c, x, t, s, keep, &errs, 0, out),
    }
}

/// `finishOp.go` from `errs[i]`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases errs.len() - i))]
fn finish_go<I: Index>(
    c: Ctx<I>,
    x: &mut Mach<I>,
    t: u32,
    s: SState,
    keep: usize,
    errs: &Vec<(u32, CedarError)>,
    i: usize,
    out: &mut Vec<Succ>,
) {
    if i >= errs.len() {
        out.push(push(x, s, keep, t));
    } else {
        let (cond, e) = errs[i];
        match branch(x, s, cond) {
            Fork::Drop => out.push(Succ::Drop),
            Fork::One(s2, b) => {
                if b {
                    out.push(raise(c, x, s2, e));
                } else {
                    finish_go(c, x, t, s2, keep, errs, i + 1, out);
                }
            }
            Fork::Two(st, sf) => {
                out.push(raise(c, x, st, e));
                finish_go(c, x, t, sf, keep, errs, i + 1, out);
            }
        }
    }
}

/// The top `n` cells, in evaluation order (bottom first); `n <= len`.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures n <= stack.len() ==> r.len() == n))]
fn top_n(stack: &Vec<u32>, n: usize) -> Vec<u32> {
    let mut v = Vec::new();
    let len = stack.len();
    if n <= len {
        let mut i: usize = len - n;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant len - n <= i <= len, len == stack.len(), n <= len, v.len() == i - (len - n),
            decreases len - i
        ))]
        while i < len {
            v.push(stack[i]);
            i += 1;
        }
    }
    v
}

/// The terms `ts` normalized under the facts.
fn norm_all<I>(t: &Terms<I>, facts: &Vec<(u32, bool)>, ts: &Vec<u32>) -> Vec<u32> {
    let mut v = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases ts.len() - i))]
    while i < ts.len() {
        v.push(norm(t, facts, ts[i]));
        i += 1;
    }
    v
}

/// An operator on the top `n` cells (`opN`).
fn op_n<I: Index>(c: Ctx<I>, x: &mut Mach<I>, s: SState, o: SOp, n: usize, out: &mut Vec<Succ>) {
    let len = s.stack.len();
    if n <= len {
        let ts = top_n(&s.stack, n);
        let tn = norm_all(&x.t, &s.facts, &ts);
        let r = sym_op(c, x, o, tn);
        finish_op(c, x, s, len - n, r, out);
    } else {
        out.push(Succ::Drop);
    }
}

/// `res[k] := v` onto the bottom `keep` cells, or a fault out of range
/// (`setSlot`).
fn set_slot(s: SState, k: usize, v: u32, keep: usize) -> Succ {
    if k < s.res.len() {
        let mut s2 = s;
        s2.pc = next_pc(s2.pc);
        s2.stack.truncate(keep);
        s2.res[k] = v;
        Succ::Next(s2)
    } else {
        Succ::Drop
    }
}

/// Pop a boolean and jump to `t` when it is `when` (`jumpIf`).
fn jump_if<I: Index>(x: &Mach<I>, s: SState, when: bool, t: usize, out: &mut Vec<Succ>) {
    let len = s.stack.len();
    if len == 0 {
        out.push(Succ::Drop);
    } else {
        let cond = s.stack[len - 1];
        let mut s1 = s;
        s1.stack.truncate(len - 1);
        match branch(x, s1, cond) {
            Fork::Drop => out.push(Succ::Drop),
            Fork::One(s2, b) => {
                let mut s3 = s2;
                s3.pc = if b == when { t } else { next_pc(s3.pc) };
                out.push(Succ::Next(s3));
            }
            Fork::Two(st, sf) => {
                let mut s3 = st;
                s3.pc = if when { t } else { next_pc(s3.pc) };
                out.push(Succ::Next(s3));
                let mut s4 = sf;
                s4.pc = if !when { t } else { next_pc(s4.pc) };
                out.push(Succ::Next(s4));
            }
        }
    }
}

/// `jmpact` on the action term `a` from `tbl[i]` (`actJump`): compare it
/// with each UID literal in order, and jump to the target of the first equal
/// one, else to `d`. The third field of an entry (the fingerprint the concrete
/// VM bisects on) is not used.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases tbl.len() - i))]
fn act_jump<I: Index>(
    c: Ctx<I>,
    x: &mut Mach<I>,
    a: u32,
    s: SState,
    tbl: &Vec<(u32, u32, u32)>,
    i: usize,
    d: u32,
    out: &mut Vec<Succ>,
) {
    if i >= tbl.len() {
        let mut s2 = s;
        s2.pc = d as usize;
        out.push(Succ::Next(s2));
    } else {
        let (r, t, _) = tbl[i];
        let u = mk_lit(c, x, cref(TAG_UID, r));
        let cond = eq_t(c, x, a, u);
        match branch(x, s, cond) {
            Fork::Drop => out.push(Succ::Drop),
            Fork::One(s2, b) => {
                if b {
                    let mut s3 = s2;
                    s3.pc = t as usize;
                    out.push(Succ::Next(s3));
                } else {
                    act_jump(c, x, a, s2, tbl, i + 1, d, out);
                }
            }
            Fork::Two(st, sf) => {
                let mut s3 = st;
                s3.pc = t as usize;
                out.push(Succ::Next(s3));
                act_jump(c, x, a, sf, tbl, i + 1, d, out);
            }
        }
    }
}

fn var<I>(c: Ctx<I>, v: Var) -> u32 {
    match v {
        Var::Principal => c.req.principal,
        Var::Action => c.req.action,
        Var::Resource => c.req.resource,
        Var::Context => c.req.context,
    }
}

fn mk_set<I: Index>(c: Ctx<I>, x: &mut Mach<I>, s: SState, n: usize, out: &mut Vec<Succ>) {
    let len = s.stack.len();
    if n <= len {
        let ts = top_n(&s.stack, n);
        match lits(&x.t, &ts) {
            Some(cs) => match build_set(c.m, &mut x.wk, &cs) {
                Folded::Val(v) => {
                    let t = mk_lit(c, x, v);
                    out.push(push(x, s, len - n, t));
                }
                Folded::Oom => {
                    x.oom = true;
                    out.push(Succ::Drop);
                }
                _ => out.push(Succ::Drop),
            },
            None => {
                let t = mk(c, x, Node::Set(ts));
                out.push(push(x, s, len - n, t));
            }
        }
    } else {
        out.push(Succ::Drop);
    }
}

/// The key of field `j` of `mr` and its position, if some `mr.idx[j]` is
/// `p`.
fn key_at(mr: &MkRec, p: u32) -> Option<u32> {
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases mr.idx.len() - j))]
    while j < mr.idx.len() {
        if mr.idx[j] == p && j < mr.keys.len() {
            return Some(mr.keys[j]);
        }
        j += 1;
    }
    None
}

/// Are the kept operands all literals; then the cells of all `n` operands
/// (a dropped one, which `op_mkrec` does not read, as `false`).
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r matches Some(cs) ==> cs.len() == ts.len()))]
fn kept_lits<I>(t: &Terms<I>, ts: &Vec<u32>, mr: &MkRec) -> Option<Vec<Cell>> {
    let mut cs = Vec::new();
    let mut p: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant p <= ts.len(), cs.len() == p, decreases ts.len() - p))]
    while p < ts.len() {
        match key_at(mr, p as u32) {
            Some(_) => match as_lit(t, ts[p]) {
                Some(cell) => cs.push(cell),
                None => {
                    return None;
                }
            },
            None => cs.push(cbool(false)),
        }
        p += 1;
    }
    Some(cs)
}

/// The kept fields, in operand order (`kept` in `stepI`).
fn kept_fields<I>(c: Ctx<I>, x: &Mach<I>, ts: &Vec<u32>, mr: &MkRec) -> Vec<(Vec<u8>, u32)> {
    let mut fs = Vec::new();
    let mut p: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases ts.len() - p))]
    while p < ts.len() {
        match key_at(mr, p as u32) {
            Some(k) => {
                let ks = seg(c.m.st, c.m.rq, c.m.li, &x.wk, k);
                let (q, kn) = str_view(ks, off(k));
                fs.push((copy_bytes(ks, q, kn), ts[p]));
            }
            None => {}
        }
        p += 1;
    }
    fs
}

fn mk_rec<I: Index>(c: Ctx<I>, x: &mut Mach<I>, s: SState, mr: &MkRec, out: &mut Vec<Succ>) {
    let len = s.stack.len();
    let n = mr.n as usize;
    if mkrec_ok(mr) && n <= len {
        let ts = top_n(&s.stack, n);
        match kept_lits(&x.t, &ts, mr) {
            Some(cs) => match build_record(&mut x.wk, &cs, mr) {
                Folded::Val(v) => {
                    let t = mk_lit(c, x, v);
                    out.push(push(x, s, len - n, t));
                }
                Folded::Oom => {
                    x.oom = true;
                    out.push(Succ::Drop);
                }
                _ => out.push(Succ::Drop),
            },
            None => {
                let fs = kept_fields(c, x, &ts, mr);
                let t = mk(c, x, Node::Record(fs));
                out.push(push(x, s, len - n, t));
            }
        }
    } else {
        out.push(Succ::Drop);
    }
}

/// `setres k`: pop a boolean into slot `k`, as 1 or 0.
fn set_res<I: Index>(c: Ctx<I>, x: &mut Mach<I>, s: SState, k: usize) -> Succ {
    let len = s.stack.len();
    if len == 0 {
        Succ::Drop
    } else {
        let cn = norm(&x.t, &s.facts, s.stack[len - 1]);
        let v = match as_bool(&x.t, cn) {
            Some(b) => tint(c.m, &x.wk, &mut x.t, if b { 1 } else { 0 }),
            None => {
                let one = tint(c.m, &x.wk, &mut x.t, 1);
                let zero = tint(c.m, &x.wk, &mut x.t, 0);
                mk(c, x, Node::Ite(cn, one, zero))
            }
        };
        set_slot(s, k, v, len - 1)
    }
}

/// The leaf of a state with outcome `o`.
fn leaf<I: Index>(c: Ctx<I>, x: &mut Mach<I>, s: &SState, o: SOut) -> Succ {
    let g = guard(c, x, s);
    Succ::Leaf(Leaf { guard: g, out: o })
}

/// Push a copy of `stack[i]`, or a fault out of range.
fn push_copy<I>(x: &Mach<I>, s: SState, i: usize) -> Succ {
    let len = s.stack.len();
    if i < len {
        let v = s.stack[i];
        push(x, s, len, v)
    } else {
        Succ::Drop
    }
}

/// One instruction (`stepI`).
fn step_i<I: Index>(c: Ctx<I>, x: &mut Mach<I>, s: SState, op: &Op, out: &mut Vec<Succ>) {
    let len = s.stack.len();
    match op {
        Op::PushBool(b) => out.push(push(x, s, len, tbool(*b))),
        Op::PushInt(i) => {
            let t = tint(c.m, &x.wk, &mut x.t, *i);
            out.push(push(x, s, len, t))
        }
        Op::PushNum(tag, i) => {
            if *tag == TAG_DEC || *tag == TAG_DT || *tag == TAG_DUR {
                let t = lit(c.m, &x.wk, &mut x.t, cnum(*tag, *i));
                out.push(push(x, s, len, t))
            } else {
                out.push(Succ::Drop)
            }
        }
        Op::PushRef(tag, a) => {
            let t = mk_lit(c, x, cref(*tag, *a));
            out.push(push(x, s, len, t))
        }
        Op::LoadVar(v) => out.push(push(x, s, len, var(c, *v))),
        Op::Jmp(t) => {
            let mut s2 = s;
            s2.pc = *t as usize;
            out.push(Succ::Next(s2))
        }
        Op::JmpAct(tbl, d) => {
            let a = norm(&x.t, &s.facts, var(c, Var::Action));
            act_jump(c, x, a, s, tbl, 0, *d, out)
        }
        Op::JmpUid(v, tbl, d) => {
            let a = norm(&x.t, &s.facts, var(c, *v));
            act_jump(c, x, a, s, tbl, 0, *d, out)
        }
        Op::JmpFalse(t) => jump_if(x, s, false, *t as usize, out),
        Op::JmpTrue(t) => jump_if(x, s, true, *t as usize, out),
        Op::Ret => {
            if len > 0 {
                let v = s.stack[len - 1];
                out.push(leaf(c, x, &s, SOut::Ok(v)))
            } else {
                out.push(Succ::Drop)
            }
        }
        Op::Not => op_n(c, x, s, SOp::Not, 1, out),
        Op::Neg => op_n(c, x, s, SOp::Neg, 1, out),
        Op::IsEmpty => op_n(c, x, s, SOp::IsEmpty, 1, out),
        Op::IsType(ty) => op_n(c, x, s, SOp::IsType(ty.clone()), 1, out),
        Op::Like(p) => op_n(c, x, s, SOp::Like(p.clone()), 1, out),
        Op::Eq => op_n(c, x, s, SOp::Eq, 2, out),
        Op::Lt => op_n(c, x, s, SOp::Lt, 2, out),
        Op::Le => op_n(c, x, s, SOp::Le, 2, out),
        Op::Add => op_n(c, x, s, SOp::Add, 2, out),
        Op::Sub => op_n(c, x, s, SOp::Sub, 2, out),
        Op::Mul => op_n(c, x, s, SOp::Mul, 2, out),
        Op::In => op_n(c, x, s, SOp::In, 2, out),
        Op::Contains => op_n(c, x, s, SOp::Contains, 2, out),
        Op::ContainsAll => op_n(c, x, s, SOp::ContainsAll, 2, out),
        Op::ContainsAny => op_n(c, x, s, SOp::ContainsAny, 2, out),
        Op::HasTag => op_n(c, x, s, SOp::HasTag, 2, out),
        Op::GetTag => op_n(c, x, s, SOp::GetTag, 2, out),
        Op::GetAttr(a, _) => op_n(c, x, s, SOp::GetAttr(a.clone()), 1, out),
        Op::HasAttr(a) => op_n(c, x, s, SOp::HasAttr(a.clone()), 1, out),
        Op::HasAttrs(chain) => {
            if len > 0 {
                let t = norm(&x.t, &s.facts, s.stack[len - 1]);
                let r = has_chain_t(c, x, t, chain, 0);
                out.push(push(x, s, len - 1, r))
            } else {
                out.push(Succ::Drop)
            }
        }
        Op::MkSet(n) => mk_set(c, x, s, *n as usize, out),
        Op::MkRec(mr) => mk_rec(c, x, s, mr, out),
        Op::DtOffset => op_n(c, x, s, SOp::DtOffset, 2, out),
        Op::DtSince => op_n(c, x, s, SOp::DtSince, 2, out),
        Op::DecLt => op_n(c, x, s, SOp::DecLt, 2, out),
        Op::DecLe => op_n(c, x, s, SOp::DecLe, 2, out),
        Op::DecGt => op_n(c, x, s, SOp::DecGt, 2, out),
        Op::DecGe => op_n(c, x, s, SOp::DecGe, 2, out),
        Op::DurMs => op_n(c, x, s, SOp::DurMs, 1, out),
        Op::DurSecs => op_n(c, x, s, SOp::DurSecs, 1, out),
        Op::DurMins => op_n(c, x, s, SOp::DurMins, 1, out),
        Op::DurHours => op_n(c, x, s, SOp::DurHours, 1, out),
        Op::DurDays => op_n(c, x, s, SOp::DurDays, 1, out),
        Op::DtTime => op_n(c, x, s, SOp::DtTime, 1, out),
        Op::DtDate => op_n(c, x, s, SOp::DtDate, 1, out),
        Op::IpV4 => op_n(c, x, s, SOp::IpV4, 1, out),
        Op::IpV6 => op_n(c, x, s, SOp::IpV6, 1, out),
        Op::IpLoopback => op_n(c, x, s, SOp::IpLoopback, 1, out),
        Op::IpMulticast => op_n(c, x, s, SOp::IpMulticast, 1, out),
        Op::IpRange(n) => op_n(c, x, s, SOp::IpRange(*n), *n as usize, out),
        Op::Raise(e) => out.push(raise(c, x, s, *e)),
        Op::Dup(k) => {
            let k = *k as usize;
            if k < len {
                out.push(push_copy(x, s, len - 1 - k))
            } else {
                out.push(Succ::Drop)
            }
        }
        Op::Nip => {
            if len >= 2 {
                let v = s.stack[len - 1];
                let mut s2 = s;
                s2.stack.truncate(len - 1);
                s2.stack[len - 2] = v;
                s2.pc = next_pc(s2.pc);
                out.push(Succ::Next(s2))
            } else {
                out.push(Succ::Drop)
            }
        }
        Op::SetRes(k) => out.push(set_res(c, x, s, *k as usize)),
        Op::SetErr(k) => {
            let e = s.err;
            out.push(set_slot(s, *k as usize, e, len))
        }
        Op::TryBeg(t) => match s.hnd {
            None => {
                let mut s2 = s;
                s2.hnd = Some((*t as usize, len));
                s2.pc = next_pc(s2.pc);
                out.push(Succ::Next(s2))
            }
            Some(_) => out.push(Succ::Drop),
        },
        Op::TryEnd => {
            let mut s2 = s;
            s2.hnd = None;
            s2.pc = next_pc(s2.pc);
            out.push(Succ::Next(s2))
        }
        Op::Pick(d) => out.push(push_copy(x, s, *d as usize)),
        Op::Halt => {
            let r = s.res.clone();
            out.push(leaf(c, x, &s, SOut::Done(r)))
        }
        // The superinstructions of cedarx (`prog::fuse`) are not in the programs
        // `decode_policy_set` returns, which this machine runs.
        Op::VarAttr(_, _, _, _)
        | Op::EqLit(_, _, _)
        | Op::LtInt(_, _)
        | Op::LeInt(_, _)
        | Op::SetResLit(_, _, _)
        | Op::VarEqLit(_, _, _, _) => out.push(Succ::Drop),
    }
}

/// One step of `s` (`step`).
fn step<I: Index>(c: Ctx<I>, x: &mut Mach<I>, s: SState, out: &mut Vec<Succ>) {
    if s.pc < c.prog.ops.len() {
        let pc = s.pc;
        step_i(c, x, s, &c.prog.ops[pc], out)
    } else {
        out.push(Succ::Drop)
    }
}

// Merging (§7).

fn fact_in(fs: &Vec<(u32, bool)>, f: (u32, bool)) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases fs.len() - i))]
    while i < fs.len() {
        if fs[i].0 == f.0 && fs[i].1 == f.1 {
            return true;
        }
        i += 1;
    }
    false
}

/// The facts of `a` that are (`keep`) or are not in `b`, in order.
fn filter_facts(a: &Vec<(u32, bool)>, b: &Vec<(u32, bool)>, keep: bool) -> Vec<(u32, bool)> {
    let mut v = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases a.len() - i))]
    while i < a.len() {
        if fact_in(b, a[i]) == keep {
            v.push(a[i]);
        }
        i += 1;
    }
    v
}

/// The disjunct a state brings to a merge: its facts not in `common`, and
/// its `rest`.
fn part<I: Index>(c: Ctx<I>, x: &mut Mach<I>, s: &SState, common: &Vec<(u32, bool)>) -> u32 {
    let own = filter_facts(&s.facts, common, false);
    facts_and(c.m, &x.wk, &mut x.t, &own, s.rest)
}

fn hnd_eq(a: Option<(usize, usize)>, b: Option<(usize, usize)>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some((t1, h1)), Some((t2, h2))) => t1 == t2 && h1 == h2,
        _ => false,
    }
}

/// States at one pc can merge when their stacks and handlers are equal
/// (`mergeable`).
fn mergeable(s1: &SState, s2: &SState) -> bool {
    s1.pc == s2.pc
        && s1.res.len() == s2.res.len()
        && hnd_eq(s1.hnd, s2.hnd)
        && ids_eq(&s1.stack, &s2.stack)
}

/// Merge `s2` into `g` (`merge g s2`): the common facts, the disjunction of
/// what is left of each guard, and `ite` on the slots and the error register.
fn merge_into<I: Index>(c: Ctx<I>, x: &mut Mach<I>, g: &mut SState, s2: SState) {
    let common = filter_facts(&g.facts, &s2.facts, true);
    let d1 = part(c, x, g, &common);
    let d2 = part(c, x, &s2, &common);
    let n = if g.res.len() <= s2.res.len() {
        g.res.len()
    } else {
        s2.res.len()
    };
    let mut res = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant n <= g.res.len(), n <= s2.res.len(), decreases n - i))]
    while i < n {
        let r = mk_ite(c.m, &x.wk, &mut x.t, d1, g.res[i], s2.res[i]);
        res.push(r);
        i += 1;
    }
    let err = mk_ite(c.m, &x.wk, &mut x.t, d1, g.err, s2.err);
    let rest = mk_or(c.m, &x.wk, &mut x.t, d1, d2);
    g.facts = common;
    g.rest = rest;
    g.res = res;
    g.err = err;
}

/// The first group `s` can merge with, or `groups.len()`.
fn find_group(groups: &Vec<SState>, s: &SState) -> usize {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= groups.len(), decreases groups.len() - i))]
    while i < groups.len() {
        if mergeable(&groups[i], s) {
            return i;
        }
        i += 1;
    }
    groups.len()
}

/// The elements of `v` in reverse order, so that popping gives them in order.
fn reversed<T>(v: Vec<T>) -> Vec<T> {
    let mut a = v;
    let mut r = Vec::new();
    let mut n = a.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant n == a.len(), decreases n))]
    while n > 0 {
        match a.pop() {
            Some(e) => r.push(e),
            None => {}
        }
        n = a.len();
    }
    r
}

/// Merge every group of mergeable states of one pc (`mergeAll`).
fn merge_all<I: Index>(c: Ctx<I>, x: &mut Mach<I>, ss: Vec<SState>) -> Vec<SState> {
    let mut todo = reversed(ss);
    let mut groups: Vec<SState> = Vec::new();
    let mut n = todo.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant n == todo.len(), decreases n))]
    while n > 0 {
        match todo.pop() {
            Some(s) => {
                let i = find_group(&groups, &s);
                if i < groups.len() {
                    merge_into(c, x, &mut groups[i], s);
                } else {
                    groups.push(s);
                }
            }
            None => {}
        }
        n = todo.len();
    }
    groups
}

// The run.

/// Insert `s` into the worklist (`insertByPc`): after the states of its pc.
fn insert_by_pc(wl: &mut Vec<(usize, Vec<SState>)>, s: SState) {
    let mut j = wl.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= wl.len(), decreases j))]
    while j > 0 && wl[j - 1].0 < s.pc {
        j -= 1;
    }
    if j > 0 && wl[j - 1].0 == s.pc {
        wl[j - 1].1.push(s);
    } else {
        let mut v = Vec::new();
        let pc = s.pc;
        v.push(s);
        // `Vec::insert` at the end is a push. The Aeneas model of `insert` fails on an index
        // equal to the length, which Rust allows, so the end is a separate case.
        if j == wl.len() {
            wl.push((pc, v));
        } else {
            wl.insert(j, (pc, v));
        }
    }
}

/// The number of states in the worklist.
fn live(wl: &Vec<(usize, Vec<SState>)>) -> u64 {
    let mut n: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases wl.len() - i))]
    while i < wl.len() {
        let k = wl[i].1.len() as u64;
        n = if n <= u64::MAX - k { n + k } else { u64::MAX };
        i += 1;
    }
    n
}

/// One round: step each of the merged states, and file the successors.
fn round<I: Index>(
    c: Ctx<I>,
    x: &mut Mach<I>,
    merged: Vec<SState>,
    wl: &mut Vec<(usize, Vec<SState>)>,
    leaves: &mut Vec<Leaf>,
    st: &mut Stats,
) {
    let mut todo = reversed(merged);
    let mut n = todo.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant n == todo.len(), decreases n))]
    while n > 0 {
        match todo.pop() {
            Some(s) => {
                let mut out: Vec<Succ> = Vec::new();
                step(c, x, s, &mut out);
                let mut rs = reversed(out);
                let mut k = rs.len();
                #[cfg_attr(verus_keep_ghost, verus_spec(invariant k == rs.len(), decreases k))]
                while k > 0 {
                    match rs.pop() {
                        Some(Succ::Next(s2)) => insert_by_pc(wl, s2),
                        Some(Succ::Leaf(l)) => leaves.push(l),
                        Some(Succ::Drop) => st.drops = inc(st.drops),
                        None => {}
                    }
                    k = rs.len();
                }
            }
            None => {}
        }
        n = todo.len();
    }
}

/// Run a program with `nres` result slots on a partial input (`runSym`).
/// The fuel bounds the number of rounds of the worklist (one per pc), as in
/// Lean: `4 · len + 16`. `terms` holds the input's terms; the run adds to it.
pub fn run_sym<I: Index>(
    prog: &Program,
    nres: usize,
    m: Mem,
    store: &PStore<I>,
    req: PRequest,
    terms: Terms<I>,
) -> Run<I> {
    let c = Ctx {
        prog,
        m,
        store,
        req,
    };
    let mut x = Mach {
        t: terms,
        wk: Vec::new(),
        oom: false,
    };
    let zero = tint(c.m, &x.wk, &mut x.t, 0);
    let mut res = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases nres - i))]
    while i < nres {
        res.push(zero);
        i += 1;
    }
    let s0 = SState {
        pc: 0,
        facts: Vec::new(),
        rest: TRUE,
        stack: Vec::new(),
        res,
        hnd: None,
        err: zero,
    };
    let mut wl: Vec<(usize, Vec<SState>)> = Vec::new();
    let mut b0 = Vec::new();
    b0.push(s0);
    wl.push((0, b0));
    let mut leaves: Vec<Leaf> = Vec::new();
    let mut st = Stats {
        steps: 0,
        merges: 0,
        drops: 0,
        max_live: 0,
    };
    let len = prog.ops.len();
    let mut fuel: usize = if len <= (usize::MAX - 16) / 4 {
        len * 4 + 16
    } else {
        usize::MAX
    };
    let mut done = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases fuel))]
    while fuel > 0 && !done && !x.oom && !x.t.full {
        fuel -= 1;
        match wl.pop() {
            None => done = true,
            Some((_, here)) => {
                let nh = here.len() as u64;
                let lw = live(&wl);
                let lv = if lw <= u64::MAX - nh {
                    lw + nh
                } else {
                    u64::MAX
                };
                st.max_live = if st.max_live < lv { lv } else { st.max_live };
                let merged = merge_all(c, &mut x, here);
                let nm = merged.len() as u64;
                st.merges = if nh >= nm && st.merges <= u64::MAX - (nh - nm) {
                    st.merges + (nh - nm)
                } else {
                    st.merges
                };
                st.steps = if st.steps <= u64::MAX - nm {
                    st.steps + nm
                } else {
                    st.steps
                };
                round(c, &mut x, merged, &mut wl, &mut leaves, &mut st);
            }
        }
    }
    let oom = x.oom;
    let full = x.t.full;
    Run {
        terms: x.t,
        wk: x.wk,
        leaves: if done && !oom && !full {
            Some(leaves)
        } else {
            None
        },
        stats: st,
        oom,
        full,
    }
}
