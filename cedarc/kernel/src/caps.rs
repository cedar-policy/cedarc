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

//! Capabilities and reads as `Vec`s with the list operations of Lean (`List.union`,
//! `List.inter`, `List.elem`, `List.contains`), on structural equality.

use crate::clone::*;
use crate::eq::*;
use crate::types::*;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `List.elem x (cs.drop i)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn cap_mem_from(cs: &Vec<Cap>, x: &Cap, i0: usize) -> bool {
    let mut i = i0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        decreases cs.len() - i
    ))]
    while i < cs.len() {
        if cap_eq(&cs[i], x) {
            return true;
        }
        i += 1;
    }
    false
}

/// `List.union c1 c2` (`foldr List.insert c2 c1`): the elements of `c1` that
/// are neither later in `c1` nor in `c2`, in order, then `c2`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn caps_union(c1: &Vec<Cap>, c2: &Vec<Cap>) -> Vec<Cap> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= c1.len(),
        decreases c1.len() - i
    ))]
    while i < c1.len() {
        if !cap_mem_from(c1, &c1[i], i + 1) && !cap_mem_from(c2, &c1[i], 0) {
            out.push(clone_cap(&c1[i]));
        }
        i += 1;
    }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= c2.len(),
        decreases c2.len() - j
    ))]
    while j < c2.len() {
        out.push(clone_cap(&c2[j]));
        j += 1;
    }
    out
}

/// `List.inter c1 c2` (`c1.filter (c2.elem ·)`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn caps_inter(c1: &Vec<Cap>, c2: &Vec<Cap>) -> Vec<Cap> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= c1.len(),
        decreases c1.len() - i
    ))]
    while i < c1.len() {
        if cap_mem_from(c2, &c1[i], 0) {
            out.push(clone_cap(&c1[i]));
        }
        i += 1;
    }
    out
}

/// `(x, .attr a) ∈ c`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn caps_has_attr(cs: &Vec<Cap>, x: &Expr, a: &Vec<u8>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= cs.len(),
        decreases cs.len() - i
    ))]
    while i < cs.len() {
        if cap_is_attr(&cs[i], x, a) {
            return true;
        }
        i += 1;
    }
    false
}

pub fn cap_is_attr(c: &Cap, x: &Expr, a: &Vec<u8>) -> bool {
    match &c.k {
        Key::Attr(b) => expr_eq(&c.e, x) && bytes_eq(b, a),
        Key::Tag(_) => false,
    }
}

/// `(x, .tag t) ∈ c`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn caps_has_tag(cs: &Vec<Cap>, x: &Expr, t: &Expr) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= cs.len(),
        decreases cs.len() - i
    ))]
    while i < cs.len() {
        if cap_is_tag(&cs[i], x, t) {
            return true;
        }
        i += 1;
    }
    false
}

pub fn cap_is_tag(c: &Cap, x: &Expr, t: &Expr) -> bool {
    match &c.k {
        Key::Attr(_) => false,
        Key::Tag(u) => expr_eq(&c.e, x) && expr_eq(u, t),
    }
}

/// `List.contains g p`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn reads_contains(g: &Vec<Read>, p: &Read) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= g.len(),
        decreases g.len() - i
    ))]
    while i < g.len() {
        if read_eq(&g[i], p) {
            return true;
        }
        i += 1;
    }
    false
}

/// `unguarded g r`: the reads of `r` not in `g`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn unguarded(g: &Vec<Read>, r: &Vec<Read>) -> Vec<Read> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= r.len(),
        decreases r.len() - i
    ))]
    while i < r.len() {
        if !reads_contains(g, &r[i]) {
            out.push(clone_read(&r[i]));
        }
        i += 1;
    }
    out
}

/// `a ++ b`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn append_reads(a: &Vec<Read>, b: &Vec<Read>) -> Vec<Read> {
    let mut out = clone_reads(a);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= b.len(),
        decreases b.len() - i
    ))]
    while i < b.len() {
        out.push(clone_read(&b[i]));
        i += 1;
    }
    out
}

pub fn cat_reads(r1: &Option<Vec<Read>>, r2: &Option<Vec<Read>>) -> Option<Vec<Read>> {
    match r1 {
        Some(a) => match r2 {
            Some(b) => Some(append_reads(a, b)),
            None => None,
        },
        None => None,
    }
}

pub fn and_reads(
    r1: &Option<Vec<Read>>,
    r2: &Option<Vec<Read>>,
    g: &Vec<Read>,
) -> Option<Vec<Read>> {
    match r2 {
        Some(b) => cat_reads(r1, &Some(unguarded(g, b))),
        None => None,
    }
}
