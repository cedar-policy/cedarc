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

//! A merged typing restricted to some of its environments (`Merged.pick`, `restrict`,
//! `restrictList`, `restrictRec`, `MergedTyping.lean:531-563`), and the clones of `Ann` and
//! `MTypedExpr`.

use crate::clone::*;
use crate::types::*;
use alloc::boxed::Box;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub fn clone_ann(a: &Ann) -> Ann {
    match a {
        Ann::Dead => Ann::Dead,
        Ann::Error => Ann::Error,
        Ann::Typed(s) => Ann::Typed(alloc::rc::Rc::clone(s)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn clone_anns(a: &Vec<Ann>) -> Vec<Ann> {
    let mut out = Vec::with_capacity(a.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        out.push(clone_ann(&a[i]));
        i += 1;
    }
    out
}

#[cfg_attr(verus_keep_ghost, verus_spec(decreases m))]
pub fn clone_mexpr(m: &MTypedExpr) -> MTypedExpr {
    match m {
        MTypedExpr::Lit(p, a) => MTypedExpr::Lit(clone_prim(p), clone_anns(a)),
        MTypedExpr::Var(v, a) => MTypedExpr::Var(clone_var(v), clone_anns(a)),
        MTypedExpr::Ite(x, y, z, a) => MTypedExpr::Ite(
            Box::new(clone_mexpr(x)),
            Box::new(clone_mexpr(y)),
            Box::new(clone_mexpr(z)),
            clone_anns(a),
        ),
        MTypedExpr::And(x, y, a) => MTypedExpr::And(
            Box::new(clone_mexpr(x)),
            Box::new(clone_mexpr(y)),
            clone_anns(a),
        ),
        MTypedExpr::Or(x, y, a) => MTypedExpr::Or(
            Box::new(clone_mexpr(x)),
            Box::new(clone_mexpr(y)),
            clone_anns(a),
        ),
        MTypedExpr::UnaryApp(op, x, a) => {
            MTypedExpr::UnaryApp(clone_unary_op(op), Box::new(clone_mexpr(x)), clone_anns(a))
        }
        MTypedExpr::BinaryApp(op, x, y, a) => MTypedExpr::BinaryApp(
            clone_binary_op(op),
            Box::new(clone_mexpr(x)),
            Box::new(clone_mexpr(y)),
            clone_anns(a),
        ),
        MTypedExpr::GetAttr(x, at, a) => {
            MTypedExpr::GetAttr(Box::new(clone_mexpr(x)), clone_bytes(at), clone_anns(a))
        }
        MTypedExpr::HasAttr(x, at, a) => {
            MTypedExpr::HasAttr(Box::new(clone_mexpr(x)), clone_bytes(at), clone_anns(a))
        }
        MTypedExpr::ExtHasAttr(x, at, l, a) => MTypedExpr::ExtHasAttr(
            Box::new(clone_mexpr(x)),
            clone_bytes(at),
            clone_path(l),
            clone_anns(a),
        ),
        MTypedExpr::Set(xs, a) => MTypedExpr::Set(clone_mexprs(xs), clone_anns(a)),
        MTypedExpr::Record(axs, a) => MTypedExpr::Record(clone_mexpr_rec(axs), clone_anns(a)),
        MTypedExpr::Call(f, xs, a) => {
            MTypedExpr::Call(clone_ext_fun(f), clone_mexprs(xs), clone_anns(a))
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(decreases xs))]
pub fn clone_mexprs(xs: &Vec<MTypedExpr>) -> Vec<MTypedExpr> {
    let mut out = Vec::with_capacity(xs.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        proof! { assert(decreases_to!(xs => xs[i as int])); }
        out.push(clone_mexpr(&xs[i]));
        i += 1;
    }
    out
}

#[cfg_attr(verus_keep_ghost, verus_spec(decreases axs))]
pub fn clone_mexpr_rec(axs: &Vec<(Vec<u8>, MTypedExpr)>) -> Vec<(Vec<u8>, MTypedExpr)> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= axs.len(),
        decreases axs.len() - i
    ))]
    while i < axs.len() {
        proof! { assert(decreases_to!(axs => axs[i as int].1)); }
        let p = &axs[i];
        out.push((clone_bytes(&p.0), clone_mexpr(&p.1)));
        i += 1;
    }
    out
}

/// `Merged.pick` (`MergedTyping.lean:531`): the annotations at the positions where `keep` is
/// `true`, up to the shorter of the two lists (`zip`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn pick(keep: &Vec<bool>, l: &Vec<Ann>) -> Vec<Ann> {
    let mut out = Vec::with_capacity(l.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= keep.len(),
        decreases keep.len() - i
    ))]
    while i < keep.len() && i < l.len() {
        if keep[i] {
            out.push(clone_ann(&l[i]));
        }
        i += 1;
    }
    out
}

/// `Merged.restrict` (`MergedTyping.lean:540`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases m))]
pub fn restrict(keep: &Vec<bool>, m: &MTypedExpr) -> MTypedExpr {
    match m {
        MTypedExpr::Lit(p, a) => MTypedExpr::Lit(clone_prim(p), pick(keep, a)),
        MTypedExpr::Var(v, a) => MTypedExpr::Var(clone_var(v), pick(keep, a)),
        MTypedExpr::Ite(x, y, z, a) => MTypedExpr::Ite(
            Box::new(restrict(keep, x)),
            Box::new(restrict(keep, y)),
            Box::new(restrict(keep, z)),
            pick(keep, a),
        ),
        MTypedExpr::And(x, y, a) => MTypedExpr::And(
            Box::new(restrict(keep, x)),
            Box::new(restrict(keep, y)),
            pick(keep, a),
        ),
        MTypedExpr::Or(x, y, a) => MTypedExpr::Or(
            Box::new(restrict(keep, x)),
            Box::new(restrict(keep, y)),
            pick(keep, a),
        ),
        MTypedExpr::UnaryApp(op, x, a) => MTypedExpr::UnaryApp(
            clone_unary_op(op),
            Box::new(restrict(keep, x)),
            pick(keep, a),
        ),
        MTypedExpr::BinaryApp(op, x, y, a) => MTypedExpr::BinaryApp(
            clone_binary_op(op),
            Box::new(restrict(keep, x)),
            Box::new(restrict(keep, y)),
            pick(keep, a),
        ),
        MTypedExpr::GetAttr(x, at, a) => {
            MTypedExpr::GetAttr(Box::new(restrict(keep, x)), clone_bytes(at), pick(keep, a))
        }
        MTypedExpr::HasAttr(x, at, a) => {
            MTypedExpr::HasAttr(Box::new(restrict(keep, x)), clone_bytes(at), pick(keep, a))
        }
        MTypedExpr::ExtHasAttr(x, at, l, a) => MTypedExpr::ExtHasAttr(
            Box::new(restrict(keep, x)),
            clone_bytes(at),
            clone_path(l),
            pick(keep, a),
        ),
        MTypedExpr::Set(xs, a) => MTypedExpr::Set(restrict_list(keep, xs), pick(keep, a)),
        MTypedExpr::Record(axs, a) => MTypedExpr::Record(restrict_rec(keep, axs), pick(keep, a)),
        MTypedExpr::Call(f, xs, a) => {
            MTypedExpr::Call(clone_ext_fun(f), restrict_list(keep, xs), pick(keep, a))
        }
    }
}

/// `Merged.restrictList` (`MergedTyping.lean:555`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases xs))]
pub fn restrict_list(keep: &Vec<bool>, xs: &Vec<MTypedExpr>) -> Vec<MTypedExpr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        proof! { assert(decreases_to!(xs => xs[i as int])); }
        out.push(restrict(keep, &xs[i]));
        i += 1;
    }
    out
}

/// `Merged.restrictRec` (`MergedTyping.lean:559`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases axs))]
pub fn restrict_rec(
    keep: &Vec<bool>,
    axs: &Vec<(Vec<u8>, MTypedExpr)>,
) -> Vec<(Vec<u8>, MTypedExpr)> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= axs.len(),
        decreases axs.len() - i
    ))]
    while i < axs.len() {
        proof! { assert(decreases_to!(axs => axs[i as int].1)); }
        let p = &axs[i];
        out.push((clone_bytes(&p.0), restrict(keep, &p.1)));
        i += 1;
    }
    out
}
