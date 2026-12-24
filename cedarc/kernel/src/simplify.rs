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

//! `CedarcSpec/Exec/Simplify.lean` (36-93): the merge of the classes of equal code of a
//! dispatch on actions.

use crate::clone::*;
use crate::eq::*;
use crate::ir::Code;
use crate::lookup::uids_contain;
use crate::types::*;
use alloc::boxed::Box;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `Code.same` (`Simplify.lean:52`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases a))]
pub fn code_same(a: &Code, b: &Code) -> bool {
    match a {
        Code::ActionEq(x) => match b {
            Code::ActionEq(y) => uid_eq(x, y),
            _ => false,
        },
        Code::UidIn(v, us, t, e) => match b {
            Code::UidIn(v2, us2, t2, e2) => {
                var_eq(v, v2) && uids_eq(us, us2) && code_same(t, t2) && code_same(e, e2)
            }
            _ => false,
        },
        Code::TypeIs(v, ty, t, e) => match b {
            Code::TypeIs(v2, ty2, t2, e2) => {
                var_eq(v, v2) && name_eq(ty, ty2) && code_same(t, t2) && code_same(e, e2)
            }
            _ => false,
        },
        Code::Lit(x) => match b {
            Code::Lit(y) => *x == *y,
            _ => false,
        },
        Code::Pick(x) => match b {
            Code::Pick(y) => *x == *y,
            _ => false,
        },
        Code::SetRes(x) => match b {
            Code::SetRes(y) => *x == *y,
            _ => false,
        },
        Code::SetErr(x) => match b {
            Code::SetErr(y) => *x == *y,
            _ => false,
        },
        Code::Seq(x, y) => match b {
            Code::Seq(x2, y2) => code_same(x, x2) && code_same(y, y2),
            _ => false,
        },
        Code::Cond(x, y) => match b {
            Code::Cond(x2, y2) => code_same(x, x2) && code_same(y, y2),
            _ => false,
        },
        Code::Handle(x, y) => match b {
            Code::Handle(x2, y2) => code_same(x, x2) && code_same(y, y2),
            _ => false,
        },
        Code::Halt => match b {
            Code::Halt => true,
            _ => false,
        },
        Code::Skip => match b {
            Code::Skip => true,
            _ => false,
        },
        Code::Expr(_) => false,
        Code::Guard(_, _) => false,
    }
}

/// Whether `v` is `.action`.
pub fn is_action(v: &RequestVar) -> bool {
    match v {
        RequestVar::Action => true,
        _ => false,
    }
}

/// `bs[i]`, replaced in `bs` by an empty class.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i < old(bs).len(),
    ensures final(bs).len() == old(bs).len()
))]
pub fn take_class(bs: &mut Vec<(Vec<Uid>, Code)>, i: usize) -> (Vec<Uid>, Code) {
    let mut b = (Vec::new(), Code::Skip);
    core::mem::swap(&mut bs[i], &mut b);
    b
}

/// `(out ++ (chainOf c).1, (chainOf c).2)`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases c))]
pub fn chain_into(c: Code, out: Vec<(Vec<Uid>, Code)>) -> (Vec<(Vec<Uid>, Code)>, Code) {
    match c {
        Code::UidIn(v, us, t, e) => {
            if is_action(&v) {
                let mut out = out;
                out.push((us, *t));
                chain_into(*e, out)
            } else {
                (out, Code::UidIn(v, us, t, e))
            }
        }
        other => (out, other),
    }
}

/// `chainOf` (`Simplify.lean:70`).
pub fn chain_of(c: Code) -> (Vec<(Vec<Uid>, Code)>, Code) {
    chain_into(c, Vec::new())
}

/// `chainBuild` (`Simplify.lean:75`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn chain_build(bs: Vec<(Vec<Uid>, Code)>, f: Code) -> Code {
    let mut bs = bs;
    let mut out = f;
    let mut i = bs.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= bs.len(),
        decreases i
    ))]
    while i > 0 {
        i -= 1;
        let b = take_class(&mut bs, i);
        out = Code::UidIn(RequestVar::Action, b.0, Box::new(b.1), Box::new(out));
    }
    out
}

/// `b.1.all fun u => !b'.1.contains u`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn disjoint(us: &Vec<Uid>, us2: &Vec<Uid>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= us.len(),
        decreases us.len() - i
    ))]
    while i < us.len() {
        if uids_contain(us2, &us[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// `rest.all (fun b' => b.1.all fun u => !b'.1.contains u)` for `b = bs[i]` and `rest` the
/// classes after it.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires i < bs.len()
))]
pub fn disjoint_from(bs: &Vec<(Vec<Uid>, Code)>, i: usize) -> bool {
    let mut j = i + 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i < bs.len(), i + 1 <= j, j <= bs.len(),
        decreases bs.len() - j
    ))]
    while j < bs.len() {
        if !disjoint(&bs[i].0, &bs[j].0) {
            return false;
        }
        j += 1;
    }
    true
}

/// `pairwiseDisj` (`Simplify.lean:80`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn pairwise_disj(bs: &Vec<(Vec<Uid>, Code)>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= bs.len(),
        decreases bs.len() - i
    ))]
    while i < bs.len() {
        if !disjoint_from(bs, i) {
            return false;
        }
        i += 1;
    }
    true
}

/// The first step of `mergeEq` on `(us, c) :: rest`: the merged class and
/// `rest.filter fun b => !c.same b.2`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires bs.len() > 0,
    ensures r.1.len() < bs.len()
))]
pub fn merge_step(bs: Vec<(Vec<Uid>, Code)>) -> ((Vec<Uid>, Code), Vec<(Vec<Uid>, Code)>) {
    let n = bs.len();
    let mut bs = bs;
    let (mut us, c0) = take_class(&mut bs, 0);
    let mut nots = Vec::new();
    let mut j = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 1 <= j <= n, bs.len() == n, nots.len() < j,
        decreases n - j
    ))]
    while j < n {
        if code_same(&c0, &bs[j].1) {
            let vs = &bs[j].0;
            let mut k = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant k <= vs.len(),
                decreases vs.len() - k
            ))]
            while k < vs.len() {
                us.push(clone_uid(&vs[k]));
                k += 1;
            }
        } else {
            nots.push(take_class(&mut bs, j));
        }
        j += 1;
    }
    ((us, c0), nots)
}

/// `mergeEq` (`Simplify.lean:86`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn merge_eq(bs: Vec<(Vec<Uid>, Code)>) -> Vec<(Vec<Uid>, Code)> {
    let mut out = Vec::new();
    let mut rest = bs;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        decreases rest.len()
    ))]
    while rest.len() > 0 {
        let r = merge_step(rest);
        out.push(r.0);
        rest = r.1;
    }
    out
}

/// `bs.filter fun b => !b.2.same f`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn drop_same(bs: Vec<(Vec<Uid>, Code)>, f: &Code) -> Vec<(Vec<Uid>, Code)> {
    let n = bs.len();
    let mut bs = bs;
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, bs.len() == n,
        decreases n - i
    ))]
    while i < n {
        if !code_same(&bs[i].1, f) {
            out.push(take_class(&mut bs, i));
        }
        i += 1;
    }
    out
}

/// `mergeChain` (`Simplify.lean:98`). A chain that is not merged is rebuilt from its
/// classes, which gives `c` back (`chainBuild (chainOf c).1 (chainOf c).2 = c`).
pub fn merge_chain(c: Code) -> Code {
    let (bs, f) = chain_of(c);
    if pairwise_disj(&bs) {
        chain_build(merge_eq(drop_same(bs, &f)), f)
    } else {
        chain_build(bs, f)
    }
}

/// `mergeAction` (`Simplify.lean:104`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases c))]
pub fn merge_action(c: Code) -> Code {
    match c {
        Code::Seq(a, b) => Code::Seq(Box::new(merge_action(*a)), Box::new(merge_action(*b))),
        Code::UidIn(v, us, t, e) => {
            if is_action(&v) {
                merge_chain(Code::UidIn(v, us, t, e))
            } else {
                Code::UidIn(v, us, t, e)
            }
        }
        other => other,
    }
}
