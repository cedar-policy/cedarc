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

//! Terms (docs/symbolic-vm-design.md §3), the counterpart of
//! `spec/CedarzSpec/Exec/Term.lean`.
//!
//! A term is a node of an arena ([`Terms`]), referred to by its id. The arena
//! is canonical: [`intern`] returns the id of an equal node when there
//! is one, so two ids are equal exactly when the terms are (`Term.beq`). Nodes
//! other than literals compare by their ids and bytes; a literal is a kernel
//! cell and compares by value (`cell_eq`), as `Term.beq` compares the values
//! of two `.lit`. The index ([`Index`]) narrows the comparisons to the nodes
//! with the same hash; [`node_hash`] gives equal nodes equal hashes (for
//! literals, equal values: a set hashes its elements with a sum, in any
//! order).
//!
//! A node is added only after its children, so a child's id is smaller than
//! its parent's.

use std::vec::Vec;

use cedarx_kernel::exec::{addr_of, cbool, cell_eq, cint};
use cedarx_kernel::schema::same_bytes;
use cedarx_kernel::{
    CedarError, Cell, PatElem, TAG_BOOL, TAG_IP, TAG_REC, TAG_SET, TAG_STR, TAG_UID, count, is_num,
    off, rd_u8, rd_u64, rec_field, seg, set_elem, str_view, tag_at, uid_key,
};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::index::Index;

/// The literal `true`; [`new_terms`] adds it first.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const TRUE: u32 = 0;
/// The literal `false`, second.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const FALSE: u32 = 1;
/// The most nodes an arena holds; [`intern`] past it sets `full`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const MAX_TERMS: usize = 0x7FFF_FFFF;

/// The read-only segments of a run: the input (`st`), the request segment
/// of the kernel (`rq`, empty: the request's values are in `st`) and the
/// program's literals (`li`). The working arena is passed on its own, since
/// the VM appends to it.
#[derive(Clone, Copy)]
pub struct Mem<'a> {
    pub st: &'a Vec<u8>,
    pub rq: &'a Vec<u8>,
    pub li: &'a Vec<u8>,
}

/// The operators of a term (`Op` in `Term.lean`): the pure instructions, the
/// reads, and `Exists`, the guard of `getatr`/`gettag` on an entity. The
/// extension operators are flat (`Op.ext` in Lean); `IpRange(n)` is
/// `isInRange` on `n` operands.
#[derive(Clone)]
pub enum SOp {
    Not,
    Neg,
    IsEmpty,
    IsType(Vec<u8>),
    Like(Vec<PatElem>),
    Eq,
    Lt,
    Le,
    Add,
    Sub,
    Mul,
    In,
    Contains,
    ContainsAll,
    ContainsAny,
    HasTag,
    GetTag,
    GetAttr(Vec<u8>),
    HasAttr(Vec<u8>),
    Exists,
    DtOffset,
    DtSince,
    DecLt,
    DecLe,
    DecGt,
    DecGe,
    DurMs,
    DurSecs,
    DurMins,
    DurHours,
    DurDays,
    DtTime,
    DtDate,
    IpV4,
    IpV6,
    IpLoopback,
    IpMulticast,
    IpRange(u32),
}

/// A term node (`Term` in `Term.lean`). Record fields are (key bytes, term).
#[derive(Clone)]
pub enum Node {
    Lit(Cell),
    Hole(u32),
    /// A UID of known (encoded) type and unknown eid.
    Uidh(u32, Vec<u8>),
    /// A record with at least these fields.
    Orec(u32, Vec<(Vec<u8>, u32)>),
    Record(Vec<(Vec<u8>, u32)>),
    Set(Vec<u32>),
    App(SOp, Vec<u32>),
    /// The boolean "the operator on these terms raises this error".
    Fails(SOp, Vec<u32>, CedarError),
    Ite(u32, u32, u32),
    Not(u32),
    And(u32, u32),
    Or(u32, u32),
}

/// The errors an operator can raise besides `typeError` (`Op.errors`), as a
/// count and the errors in order.
pub fn op_errors(o: &SOp) -> (u32, CedarError, CedarError) {
    match o {
        SOp::Neg | SOp::Add | SOp::Sub | SOp::Mul => (
            1,
            CedarError::ArithBoundsError,
            CedarError::ArithBoundsError,
        ),
        SOp::GetAttr(_) => (
            2,
            CedarError::EntityDoesNotExist,
            CedarError::AttrDoesNotExist,
        ),
        SOp::GetTag => (
            2,
            CedarError::EntityDoesNotExist,
            CedarError::TagDoesNotExist,
        ),
        SOp::DtOffset | SOp::DtSince | SOp::DtDate => {
            (1, CedarError::ExtensionError, CedarError::ExtensionError)
        }
        _ => (0, CedarError::TypeError, CedarError::TypeError),
    }
}

// Equality of nodes.

/// The variant of an operator, as a number.
pub fn op_code(o: &SOp) -> u8 {
    match o {
        SOp::Not => 0,
        SOp::Neg => 1,
        SOp::IsEmpty => 2,
        SOp::IsType(_) => 3,
        SOp::Like(_) => 4,
        SOp::Eq => 5,
        SOp::Lt => 6,
        SOp::Le => 7,
        SOp::Add => 8,
        SOp::Sub => 9,
        SOp::Mul => 10,
        SOp::In => 11,
        SOp::Contains => 12,
        SOp::ContainsAll => 13,
        SOp::ContainsAny => 14,
        SOp::HasTag => 15,
        SOp::GetTag => 16,
        SOp::GetAttr(_) => 17,
        SOp::HasAttr(_) => 18,
        SOp::Exists => 19,
        SOp::DtOffset => 20,
        SOp::DtSince => 21,
        SOp::DecLt => 22,
        SOp::DecLe => 23,
        SOp::DecGt => 24,
        SOp::DecGe => 25,
        SOp::DurSecs => 26,
        SOp::DurMins => 27,
        SOp::DurHours => 28,
        SOp::DurDays => 29,
        SOp::DtTime => 30,
        SOp::DtDate => 31,
        SOp::IpV4 => 32,
        SOp::IpV6 => 33,
        SOp::IpLoopback => 34,
        SOp::IpMulticast => 35,
        SOp::IpRange(_) => 36,
        SOp::DurMs => 37,
    }
}

/// The number of an error.
pub fn err_code(e: CedarError) -> u8 {
    match e {
        CedarError::EntityDoesNotExist => 0,
        CedarError::AttrDoesNotExist => 1,
        CedarError::TagDoesNotExist => 2,
        CedarError::TypeError => 3,
        CedarError::ArithBoundsError => 4,
        CedarError::ExtensionError => 5,
    }
}

pub fn vbytes_eq(a: &Vec<u8>, b: &Vec<u8>) -> bool {
    a.len() == b.len() && same_bytes(a, 0, b, 0, a.len())
}

/// The operands `[a]`.
pub fn one(a: u32) -> Vec<u32> {
    let mut v = Vec::new();
    v.push(a);
    v
}

/// The operands `[a, b]`.
pub fn two(a: u32, b: u32) -> Vec<u32> {
    let mut v = Vec::new();
    v.push(a);
    v.push(b);
    v
}

pub fn ids_eq(a: &Vec<u32>, b: &Vec<u32>) -> bool {
    a.len() == b.len() && ids_eq_from(a, b)
}

/// The elements agree up to the shorter length.
fn ids_eq_from(a: &Vec<u32>, b: &Vec<u32>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases a.len() - i))]
    while i < a.len() {
        if i >= b.len() || a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

pub fn fields_eq(a: &Vec<(Vec<u8>, u32)>, b: &Vec<(Vec<u8>, u32)>) -> bool {
    a.len() == b.len() && fields_eq_from(a, b)
}

/// The elements agree up to the shorter length.
fn fields_eq_from(a: &Vec<(Vec<u8>, u32)>, b: &Vec<(Vec<u8>, u32)>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases a.len() - i))]
    while i < a.len() {
        if i >= b.len() || a[i].1 != b[i].1 || !vbytes_eq(&a[i].0, &b[i].0) {
            return false;
        }
        i += 1;
    }
    true
}

fn pat_elem_eq(a: PatElem, b: PatElem) -> bool {
    match (a, b) {
        (PatElem::Star, PatElem::Star) => true,
        (PatElem::Char(x), PatElem::Char(y)) => x == y,
        _ => false,
    }
}

pub fn pat_eq(a: &Vec<PatElem>, b: &Vec<PatElem>) -> bool {
    a.len() == b.len() && pat_eq_from(a, b)
}

/// The elements agree up to the shorter length.
fn pat_eq_from(a: &Vec<PatElem>, b: &Vec<PatElem>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases a.len() - i))]
    while i < a.len() {
        if i >= b.len() || !pat_elem_eq(a[i], b[i]) {
            return false;
        }
        i += 1;
    }
    true
}

pub fn op_eq(a: &SOp, b: &SOp) -> bool {
    match (a, b) {
        (SOp::IsType(x), SOp::IsType(y)) => vbytes_eq(x, y),
        (SOp::Like(x), SOp::Like(y)) => pat_eq(x, y),
        (SOp::GetAttr(x), SOp::GetAttr(y)) => vbytes_eq(x, y),
        (SOp::HasAttr(x), SOp::HasAttr(y)) => vbytes_eq(x, y),
        (SOp::IpRange(x), SOp::IpRange(y)) => *x == *y,
        (SOp::IsType(_), _)
        | (SOp::Like(_), _)
        | (SOp::GetAttr(_), _)
        | (SOp::HasAttr(_), _)
        | (SOp::IpRange(_), _) => false,
        _ => op_code(a) == op_code(b),
    }
}

/// Equality of nodes: literals by value, others by structure.
pub fn node_eq(m: Mem, wk: &Vec<u8>, a: &Node, b: &Node) -> bool {
    match (a, b) {
        (Node::Lit(c), Node::Lit(d)) => cell_eq(m.st, m.rq, m.li, wk, *c, *d),
        (Node::Hole(x), Node::Hole(y)) => *x == *y,
        (Node::Uidh(x, t), Node::Uidh(y, u)) => *x == *y && vbytes_eq(t, u),
        (Node::Orec(x, fs), Node::Orec(y, gs)) => *x == *y && fields_eq(fs, gs),
        (Node::Record(fs), Node::Record(gs)) => fields_eq(fs, gs),
        (Node::Set(ts), Node::Set(us)) => ids_eq(ts, us),
        (Node::App(o, ts), Node::App(p, us)) => op_eq(o, p) && ids_eq(ts, us),
        (Node::Fails(o, ts, e), Node::Fails(p, us, f)) => {
            op_eq(o, p) && ids_eq(ts, us) && err_code(*e) == err_code(*f)
        }
        (Node::Ite(a1, b1, c1), Node::Ite(a2, b2, c2)) => *a1 == *a2 && *b1 == *b2 && *c1 == *c2,
        (Node::Not(a1), Node::Not(a2)) => *a1 == *a2,
        (Node::And(a1, b1), Node::And(a2, b2)) => *a1 == *a2 && *b1 == *b2,
        (Node::Or(a1, b1), Node::Or(a2, b2)) => *a1 == *a2 && *b1 == *b2,
        _ => false,
    }
}

// Hashing.

/// One round of mixing.
pub fn mix(h: u64, x: u64) -> u64 {
    let z = (h ^ x).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    z ^ (z >> 29)
}

/// A hash of `s[o..o+n]` (bytes out of range read 0).
pub fn bytes_hash(h: u64, s: &Vec<u8>, o: usize, n: usize) -> u64 {
    let mut r = mix(h, n as u64);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases n - i))]
    while i < n {
        let p = if o <= usize::MAX - i {
            o + i
        } else {
            usize::MAX
        };
        r = mix(r, rd_u8(s, p) as u64);
        i += 1;
    }
    r
}

pub fn vec_hash(h: u64, v: &Vec<u8>) -> u64 {
    bytes_hash(h, v, 0, v.len())
}

pub fn ids_hash(h: u64, v: &Vec<u32>) -> u64 {
    let mut r = mix(h, v.len() as u64);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases v.len() - i))]
    while i < v.len() {
        r = mix(r, v[i] as u64);
        i += 1;
    }
    r
}

pub fn fields_hash(h: u64, v: &Vec<(Vec<u8>, u32)>) -> u64 {
    let mut r = mix(h, v.len() as u64);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases v.len() - i))]
    while i < v.len() {
        r = vec_hash(r, &v[i].0);
        r = mix(r, v[i].1 as u64);
        i += 1;
    }
    r
}

fn pat_hash(h: u64, v: &Vec<PatElem>) -> u64 {
    let mut r = mix(h, v.len() as u64);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases v.len() - i))]
    while i < v.len() {
        r = match v[i] {
            PatElem::Star => mix(r, 0x1_0000_0000),
            PatElem::Char(c) => mix(r, c as u64),
        };
        i += 1;
    }
    r
}

pub fn op_hash(h: u64, o: &SOp) -> u64 {
    let r = mix(h, op_code(o) as u64);
    match o {
        SOp::IsType(x) | SOp::GetAttr(x) | SOp::HasAttr(x) => vec_hash(r, x),
        SOp::Like(p) => pat_hash(r, p),
        SOp::IpRange(n) => mix(r, *n as u64),
        _ => r,
    }
}

/// A hash of the value at `a` that agrees with `ref_eq`: a set adds the
/// hashes of its elements, which equal sets may list in different orders.
/// Elements and fields at an address not below `a` (which a packed value
/// does not have) hash to 0.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases a, 2int))]
pub fn vhash_at(m: Mem, wk: &Vec<u8>, a: u32) -> u64 {
    let s = seg(m.st, m.rq, m.li, wk, a);
    let o = off(a);
    let t = tag_at(s, o);
    if t == TAG_BOOL {
        mix(TAG_BOOL as u64, if rd_u8(s, o + 1) != 0 { 1 } else { 0 })
    } else if is_num(t) {
        mix(t as u64, rd_u64(s, o + 1))
    } else if t == TAG_STR {
        let (p, n) = str_view(s, o);
        bytes_hash(TAG_STR as u64, s, p, n)
    } else if t == TAG_UID {
        let (p, n) = uid_key(s, o);
        bytes_hash(TAG_UID as u64, s, p, n)
    } else if t == TAG_IP {
        bytes_hash(TAG_IP as u64, s, o + 1, 18)
    } else if t == TAG_SET {
        let n = count(s, o);
        mix(mix(TAG_SET as u64, n as u64), set_sum(m, wk, a, n))
    } else if t == TAG_REC {
        let n = count(s, o);
        rec_hash(m, wk, a, n)
    } else {
        mix(0xFF, t as u64)
    }
}

/// The sum of the hashes of the `n` elements of the set at `a`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases a, 1int))]
fn set_sum(m: Mem, wk: &Vec<u8>, a: u32, n: u32) -> u64 {
    let s = seg(m.st, m.rq, m.li, wk, a);
    let o = off(a);
    let mut sum: u64 = 0;
    let mut i: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant o < cedarx_kernel::SEG_MAX, decreases n - i))]
    while i < n {
        let e = set_elem(s, o, i);
        if e < a {
            sum = sum.wrapping_add(vhash_at(m, wk, e));
        }
        i += 1;
    }
    sum
}

/// The hash of the `n` fields of the record at `a`, in order.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases a, 1int))]
fn rec_hash(m: Mem, wk: &Vec<u8>, a: u32, n: u32) -> u64 {
    let s = seg(m.st, m.rq, m.li, wk, a);
    let o = off(a);
    let mut h = mix(TAG_REC as u64, n as u64);
    let mut i: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant o < cedarx_kernel::SEG_MAX, decreases n - i))]
    while i < n {
        let (k, v) = rec_field(s, o, i);
        let ks = seg(m.st, m.rq, m.li, wk, k);
        let (p, kn) = str_view(ks, off(k));
        h = bytes_hash(h, ks, p, kn);
        if v < a {
            h = mix(h, vhash_at(m, wk, v));
        }
        i += 1;
    }
    h
}

/// The hash of the value of a cell, which agrees with `cell_eq`.
pub fn vhash(m: Mem, wk: &Vec<u8>, c: Cell) -> u64 {
    if c.tag == TAG_BOOL {
        mix(TAG_BOOL as u64, if c.pay != 0 { 1 } else { 0 })
    } else if is_num(c.tag) {
        mix(c.tag as u64, c.pay)
    } else {
        vhash_at(m, wk, addr_of(c))
    }
}

/// The hash of a node, which agrees with [`node_eq`].
pub fn node_hash(m: Mem, wk: &Vec<u8>, n: &Node) -> u64 {
    match n {
        Node::Lit(c) => vhash(m, wk, *c),
        Node::Hole(x) => mix(100, *x as u64),
        Node::Uidh(x, t) => vec_hash(mix(101, *x as u64), t),
        Node::Orec(x, fs) => fields_hash(mix(102, *x as u64), fs),
        Node::Record(fs) => fields_hash(103, fs),
        Node::Set(ts) => ids_hash(104, ts),
        Node::App(o, ts) => ids_hash(op_hash(105, o), ts),
        Node::Fails(o, ts, e) => mix(ids_hash(op_hash(106, o), ts), err_code(*e) as u64),
        Node::Ite(a, b, c) => mix(mix(mix(107, *a as u64), *b as u64), *c as u64),
        Node::Not(a) => mix(108, *a as u64),
        Node::And(a, b) => mix(mix(109, *a as u64), *b as u64),
        Node::Or(a, b) => mix(mix(110, *a as u64), *b as u64),
    }
}

// The arena.

/// The term arena. `full` is set when an `intern` found the arena full; the
/// run then fails, and the id it returned means nothing.
#[derive(Clone)]
pub struct Terms<I> {
    pub nodes: Vec<Node>,
    pub idx: I,
    pub full: bool,
}

/// The first id among `cands` whose node equals `n`.
fn find_in(m: Mem, wk: &Vec<u8>, nodes: &Vec<Node>, cands: &Vec<u32>, n: &Node) -> Option<u32> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases cands.len() - i))]
    while i < cands.len() {
        let k = cands[i];
        if (k as usize) < nodes.len() && node_eq(m, wk, &nodes[k as usize], n) {
            return Some(k);
        }
        i += 1;
    }
    None
}

/// The id of a node equal to `n` with hash `h`, if there is one.
fn lookup<I: Index>(
    m: Mem,
    wk: &Vec<u8>,
    idx: &I,
    nodes: &Vec<Node>,
    h: u64,
    n: &Node,
) -> Option<u32> {
    match idx.find(h) {
        Some(c) => find_in(m, wk, nodes, c, n),
        None => None,
    }
}

/// The id of `n` in `t`, adding it if it is new.
pub fn intern<I: Index>(m: Mem, wk: &Vec<u8>, t: &mut Terms<I>, n: Node) -> u32 {
    let h = node_hash(m, wk, &n);
    let found = lookup(m, wk, &t.idx, &t.nodes, h, &n);
    match found {
        Some(k) => k,
        None => {
            if t.nodes.len() >= MAX_TERMS {
                t.full = true;
                FALSE
            } else {
                let k = t.nodes.len() as u32;
                t.nodes.push(n);
                t.idx.add(h, k);
                k
            }
        }
    }
}

/// An arena with `true` and `false`.
pub fn new_terms<I: Index>(idx: I) -> Terms<I> {
    let e: Vec<u8> = Vec::new();
    let m = Mem {
        st: &e,
        rq: &e,
        li: &e,
    };
    let mut t = Terms {
        nodes: Vec::new(),
        idx,
        full: false,
    };
    let _ = intern(m, &e, &mut t, Node::Lit(cbool(true)));
    let _ = intern(m, &e, &mut t, Node::Lit(cbool(false)));
    t
}

/// The id of the literal `c`, by value. A bool's payload is made 0 or 1.
pub fn lit<I: Index>(m: Mem, wk: &Vec<u8>, t: &mut Terms<I>, c: Cell) -> u32 {
    let c2 = if c.tag == TAG_BOOL {
        cbool(c.pay != 0)
    } else {
        c
    };
    intern(m, wk, t, Node::Lit(c2))
}

pub fn tbool(b: bool) -> u32 {
    if b { TRUE } else { FALSE }
}

pub fn tint<I: Index>(m: Mem, wk: &Vec<u8>, t: &mut Terms<I>, i: i64) -> u32 {
    lit(m, wk, t, cint(i))
}

// Reading nodes. Each returns owned data.

pub fn as_lit<I>(t: &Terms<I>, x: u32) -> Option<Cell> {
    if (x as usize) < t.nodes.len() {
        match &t.nodes[x as usize] {
            Node::Lit(c) => Some(*c),
            _ => None,
        }
    } else {
        None
    }
}

/// `Term.asBool?`.
pub fn as_bool<I>(t: &Terms<I>, x: u32) -> Option<bool> {
    match as_lit(t, x) {
        Some(c) => {
            if c.tag == TAG_BOOL {
                Some(c.pay != 0)
            } else {
                None
            }
        }
        None => None,
    }
}

pub fn is_lit<I>(t: &Terms<I>, x: u32) -> bool {
    match as_lit(t, x) {
        Some(_) => true,
        None => false,
    }
}

/// The operands of `x` if it is `a == b`.
pub fn eq_args<I>(t: &Terms<I>, x: u32) -> Option<(u32, u32)> {
    if (x as usize) < t.nodes.len() {
        match &t.nodes[x as usize] {
            Node::App(SOp::Eq, ts) => {
                if ts.len() == 2 {
                    Some((ts[0], ts[1]))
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

/// The operand of `x` if it is `!c`.
pub fn not_arg<I>(t: &Terms<I>, x: u32) -> Option<u32> {
    if (x as usize) < t.nodes.len() {
        match &t.nodes[x as usize] {
            Node::Not(c) => Some(*c),
            _ => None,
        }
    } else {
        None
    }
}

/// The type of `x` if it is a UID of known type.
pub fn uidh_ty<I>(t: &Terms<I>, x: u32) -> Option<Vec<u8>> {
    if (x as usize) < t.nodes.len() {
        match &t.nodes[x as usize] {
            Node::Uidh(_, ty) => Some(ty.clone()),
            _ => None,
        }
    } else {
        None
    }
}

/// The fields of `x` if it is a `Record` (`false`) or an `Orec` (`true`).
pub fn rec_node<I>(t: &Terms<I>, x: u32) -> Option<(Vec<(Vec<u8>, u32)>, bool)> {
    if (x as usize) < t.nodes.len() {
        match &t.nodes[x as usize] {
            Node::Record(fs) => Some((fs.clone(), false)),
            Node::Orec(_, fs) => Some((fs.clone(), true)),
            _ => None,
        }
    } else {
        None
    }
}
