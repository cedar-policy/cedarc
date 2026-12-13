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

//! The helpers of `CedarcSpec/Exec/IR.lean` (76-207): sequences, the dispatch chains, the
//! classes of actions, the groups of pinned items and of environments by type.
//!
//! The Lean functions with a function argument take, in Rust, the values of that function
//! precomputed (`group_by_key`, `pinned_groups`: `keys[i]` is `key xs[i]`) or a trait for
//! it (`largest_last`: `size`, always `(·.2.length)` in `cedarc`). The copies the Lean
//! lists share are clones here (`Class::dup`, `SizeOf::dup`).

use crate::clone::*;
use crate::compiler::add_nat;
use crate::eq::*;
use crate::err::CompileErr;
use crate::ir::Code;
use crate::lookup::uids_contain;
use crate::restrict::clone_mexpr;
use crate::types::*;
use alloc::boxed::Box;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// A copy of a `Code`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases c))]
pub fn clone_code(c: &Code) -> Code {
    match c {
        Code::Expr(m) => Code::Expr(clone_mexpr(m)),
        Code::ActionEq(u) => Code::ActionEq(clone_uid(u)),
        Code::UidIn(v, us, t, e) => Code::UidIn(
            clone_var(v),
            clone_uids(us),
            Box::new(clone_code(t)),
            Box::new(clone_code(e)),
        ),
        Code::TypeIs(v, n, t, e) => Code::TypeIs(
            clone_var(v),
            clone_name(n),
            Box::new(clone_code(t)),
            Box::new(clone_code(e)),
        ),
        Code::Lit(b) => Code::Lit(*b),
        Code::Pick(d) => Code::Pick(*d),
        Code::SetRes(k) => Code::SetRes(*k),
        Code::SetErr(k) => Code::SetErr(*k),
        Code::Seq(a, b) => Code::Seq(Box::new(clone_code(a)), Box::new(clone_code(b))),
        Code::Cond(a, b) => Code::Cond(Box::new(clone_code(a)), Box::new(clone_code(b))),
        Code::Handle(a, b) => Code::Handle(Box::new(clone_code(a)), Box::new(clone_code(b))),
        Code::Guard(m, t) => Code::Guard(clone_mexpr(m), Box::new(clone_code(t))),
        Code::Halt => Code::Halt,
        Code::Skip => Code::Skip,
    }
}

/// `cs[i]`, replaced in `cs` by `Code::Skip`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i < old(cs).len(),
    ensures final(cs).len() == old(cs).len()
))]
pub fn take_code(cs: &mut Vec<Code>, i: usize) -> Code {
    let mut c = Code::Skip;
    core::mem::swap(&mut cs[i], &mut c);
    c
}

/// `seqs` (`IR.lean:92`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn seqs(mut cs: Vec<Code>) -> Code {
    let mut out = Code::Skip;
    let mut i = cs.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= cs.len(),
        decreases i
    ))]
    while i > 0 {
        i -= 1;
        out = Code::Seq(Box::new(take_code(&mut cs, i)), Box::new(out));
    }
    out
}

/// `dispatchIn` (`IR.lean:105`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn dispatch_in(cs: &Vec<(Vec<Uid>, Code)>) -> Code {
    if cs.len() == 0 {
        return Code::Halt;
    }
    let mut i = cs.len() - 1;
    let mut out = clone_code(&cs[i].1);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i < cs.len(),
        decreases i
    ))]
    while i > 0 {
        i -= 1;
        out = Code::UidIn(
            Var::Action,
            clone_uids(&cs[i].0),
            Box::new(clone_code(&cs[i].1)),
            Box::new(out),
        );
    }
    out
}

/// `[u]`.
pub fn singleton_uid(u: Uid) -> Vec<Uid> {
    let mut us = Vec::new();
    us.push(u);
    us
}

/// `uidChain` (`IR.lean:117`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn uid_chain(v: &Var, gs: &Vec<(Uid, Code)>) -> Code {
    let mut out = Code::Skip;
    let mut i = gs.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= gs.len(),
        decreases i
    ))]
    while i > 0 {
        i -= 1;
        out = Code::UidIn(
            clone_var(v),
            singleton_uid(clone_uid(&gs[i].0)),
            Box::new(clone_code(&gs[i].1)),
            Box::new(out),
        );
    }
    out
}

/// `pinVars` (`IR.lean:122`).
pub fn pin_vars() -> Vec<Var> {
    let mut vs = Vec::new();
    vs.push(Var::Principal);
    vs.push(Var::Resource);
    vs
}

/// `(gs.map (·.2.length)).sum`; `Overflow` if it does not fit in a `usize`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn sum_lens<A>(gs: &Vec<(Uid, Vec<A>)>) -> Result<usize, CompileErr> {
    let mut n: usize = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= gs.len(),
        decreases gs.len() - i
    ))]
    while i < gs.len() {
        match add_nat(n, gs[i].1.len()) {
            Ok(m) => n = m,
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(n)
}

/// `gs.all fun g => 4 ≤ 2 * (n - g.2.length)`, with `4 ≤ 2 * d` written `2 ≤ d`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn all_far<A>(gs: &Vec<(Uid, Vec<A>)>, n: usize) -> bool {
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= gs.len(),
        decreases gs.len() - j
    ))]
    while j < gs.len() {
        let l = gs[j].1.len();
        if l > n || n - l < 2 {
            return false;
        }
        j += 1;
    }
    true
}

/// `paysPinned` (`IR.lean:128`). `Overflow` if the number of items does not fit in a
/// `usize`.
pub fn pays_pinned<A>(gs: &Vec<(Uid, Vec<A>)>) -> Result<bool, CompileErr> {
    match sum_lens(gs) {
        Ok(n) => Ok(8 <= n && all_far(gs, n)),
        Err(e) => Err(e),
    }
}

/// The key equality of `addToClass` and `groupByKey` (`BEq κ`), and copies of keys and
/// elements.
pub trait Class<K, A> {
    fn key_eq(&self, a: &K, b: &K) -> bool;
    fn dup_key(&self, k: &K) -> K;
    fn dup(&self, x: &A) -> A;
}

/// The index of the first class of `gs` whose key equals `k`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(j) ==> j < gs.len()
))]
pub fn find_class<K, A, C: Class<K, A>>(c: &C, k: &K, gs: &Vec<(K, Vec<A>)>) -> Option<usize> {
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= gs.len(),
        decreases gs.len() - j
    ))]
    while j < gs.len() {
        if c.key_eq(&gs[j].0, k) {
            return Some(j);
        }
        j += 1;
    }
    None
}

/// `addToClass` (`IR.lean:145`): in place, on the first class whose key equals `k`.
pub fn add_to_class<K, A, C: Class<K, A>>(
    c: &C,
    k: K,
    x: A,
    gs: Vec<(K, Vec<A>)>,
) -> Vec<(K, Vec<A>)> {
    let mut gs = gs;
    match find_class(c, &k, &gs) {
        Some(j) => gs[j].1.push(x),
        None => {
            let mut xs = Vec::new();
            xs.push(x);
            gs.push((k, xs))
        }
    }
    gs
}

/// `groupByKey key xs` (`IR.lean:150`), with `keys[i]` the key of `xs[i]`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn group_by_key<K, A, C: Class<K, A>>(c: &C, keys: &Vec<K>, xs: &Vec<A>) -> Vec<(K, Vec<A>)> {
    let mut gs: Vec<(K, Vec<A>)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() && i < keys.len() {
        gs = add_to_class(c, c.dup_key(&keys[i]), c.dup(&xs[i]), gs);
        i += 1;
    }
    gs
}

/// The `size` of `largestLast`, and a copy of an element.
pub trait SizeOf<T> {
    fn size(&self, x: &T) -> usize;
    fn dup(&self, x: &T) -> T;
}

/// `largestLast` (`IR.lean:155`): the bubble pass, `cur` the index of the `a` of
/// `a :: b :: l`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn largest_last<T, S: SizeOf<T>>(s: &S, xs: &Vec<T>) -> Vec<T> {
    let mut out = Vec::new();
    if xs.len() == 0 {
        return out;
    }
    let mut cur = 0;
    let mut j = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 1 <= j <= xs.len(), cur < j,
        decreases xs.len() - j
    ))]
    while j < xs.len() {
        if s.size(&xs[j]) < s.size(&xs[cur]) {
            out.push(s.dup(&xs[j]));
        } else {
            out.push(s.dup(&xs[cur]));
            cur = j;
        }
        j += 1;
    }
    out.push(s.dup(&xs[cur]));
    out
}

/// `pinOf` (`IR.lean:170`).
pub fn pin_of(v: &Var, p: &Policy) -> Option<Uid> {
    match v {
        Var::Principal => match &p.principal_scope {
            Scope::Eq(u) => Some(clone_uid(u)),
            _ => None,
        },
        Var::Resource => match &p.resource_scope {
            Scope::Eq(u) => Some(clone_uid(u)),
            _ => None,
        },
        _ => None,
    }
}

/// `List.eraseDups` on UIDs: the first occurrence of each.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn erase_dups_uids(us: &Vec<Uid>) -> Vec<Uid> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= us.len(),
        decreases us.len() - i
    ))]
    while i < us.len() {
        if !uids_contain(&out, &us[i]) {
            out.push(clone_uid(&us[i]));
        }
        i += 1;
    }
    out
}

/// Whether `n` is in `ns`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn names_contain(ns: &Vec<Name>, n: &Name) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ns.len(),
        decreases ns.len() - i
    ))]
    while i < ns.len() {
        if name_eq(&ns[i], n) {
            return true;
        }
        i += 1;
    }
    false
}

/// `List.eraseDups` on entity types: the first occurrence of each.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn erase_dups_names(ns: &Vec<Name>) -> Vec<Name> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ns.len(),
        decreases ns.len() - i
    ))]
    while i < ns.len() {
        if !names_contain(&out, &ns[i]) {
            out.push(clone_name(&ns[i]));
        }
        i += 1;
    }
    out
}

/// `k == some u`.
pub fn key_is(k: &Option<Uid>, u: &Uid) -> bool {
    match k {
        Some(k) => uid_eq(k, u),
        None => false,
    }
}

/// The elements of `xs` whose key is `some u` (`xs.filter fun x => key x == some u`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn with_key<A, C: Class<Uid, A>>(
    c: &C,
    keys: &Vec<Option<Uid>>,
    xs: &Vec<A>,
    u: &Uid,
) -> Vec<A> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() && i < keys.len() {
        if key_is(&keys[i], u) {
            out.push(c.dup(&xs[i]));
        }
        i += 1;
    }
    out
}

/// `pinnedGroups key xs` (`IR.lean:179`), with `keys[i]` the key of `xs[i]`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn pinned_groups<A, C: Class<Uid, A>>(
    c: &C,
    keys: &Vec<Option<Uid>>,
    xs: &Vec<A>,
) -> Vec<(Uid, Vec<A>)> {
    let mut some = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= keys.len(),
        decreases keys.len() - i
    ))]
    while i < keys.len() {
        match &keys[i] {
            Some(k) => some.push(clone_uid(k)),
            None => {}
        }
        i += 1;
    }
    let ks = erase_dups_uids(&some);
    let mut out = Vec::new();
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= ks.len(),
        decreases ks.len() - j
    ))]
    while j < ks.len() {
        out.push((clone_uid(&ks[j]), with_key(c, keys, xs, &ks[j])));
        j += 1;
    }
    out
}

/// `varType` (`IR.lean:190`).
pub fn var_type(v: &Var, env: &Env) -> Name {
    match v {
        Var::Principal => clone_name(&env.reqty.principal),
        Var::Action => clone_name(&env.reqty.action.ty),
        _ => clone_name(&env.reqty.resource),
    }
}

/// The `size` `(·.2.length)` of the groups of environments.
pub struct EnvGroupSize;

impl SizeOf<(Name, Vec<Env>)> for EnvGroupSize {
    fn size(&self, x: &(Name, Vec<Env>)) -> usize {
        x.1.len()
    }
    fn dup(&self, x: &(Name, Vec<Env>)) -> (Name, Vec<Env>) {
        (clone_name(&x.0), clone_envs(&x.1))
    }
}

/// A copy of a list of environments.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn clone_envs(envs: &Vec<Env>) -> Vec<Env> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= envs.len(),
        decreases envs.len() - i
    ))]
    while i < envs.len() {
        out.push(clone_env(&envs[i]));
        i += 1;
    }
    out
}

/// `envs.filter (varType v · == t)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn envs_of_type(v: &Var, envs: &Vec<Env>, t: &Name) -> Vec<Env> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= envs.len(),
        decreases envs.len() - i
    ))]
    while i < envs.len() {
        if name_eq(&var_type(v, &envs[i]), t) {
            out.push(clone_env(&envs[i]));
        }
        i += 1;
    }
    out
}

/// `groupsOf` (`IR.lean:197`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn groups_of(v: &Var, envs: &Vec<Env>) -> Vec<(Name, Vec<Env>)> {
    let mut tys = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= envs.len(),
        decreases envs.len() - i
    ))]
    while i < envs.len() {
        tys.push(var_type(v, &envs[i]));
        i += 1;
    }
    let ts = erase_dups_names(&tys);
    let mut gs = Vec::new();
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= ts.len(),
        decreases ts.len() - j
    ))]
    while j < ts.len() {
        gs.push((clone_name(&ts[j]), envs_of_type(v, envs, &ts[j])));
        j += 1;
    }
    largest_last(&EnvGroupSize, &gs)
}

/// `envActions` (`IR.lean:202`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn env_actions(envs: &Vec<Env>) -> Vec<Uid> {
    let mut acts = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= envs.len(),
        decreases envs.len() - i
    ))]
    while i < envs.len() {
        acts.push(clone_uid(&envs[i].reqty.action));
        i += 1;
    }
    erase_dups_uids(&acts)
}

/// `envsOf` (`IR.lean:206`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn envs_of(envs: &Vec<Env>, us: &Vec<Uid>) -> Vec<Env> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= envs.len(),
        decreases envs.len() - i
    ))]
    while i < envs.len() {
        if uids_contain(us, &envs[i].reqty.action) {
            out.push(clone_env(&envs[i]));
        }
        i += 1;
    }
    out
}

/// `splitVars` (`IR.lean:210`).
pub fn split_vars() -> Vec<Var> {
    let mut vs = Vec::new();
    vs.push(Var::Principal);
    vs.push(Var::Resource);
    vs
}

/// `testCost` (`IR.lean:215`). `Overflow` if `3 * min (k + 1) (n - 1)` does not fit in a
/// `usize`.
pub fn test_cost(k: usize, n: usize) -> Result<usize, CompileErr> {
    let m = min_succ(k, pred(n));
    if m > usize::MAX / 3 {
        Err(CompileErr::Overflow)
    } else {
        Ok(3 * m)
    }
}

/// `n - 1` on `Nat`.
#[inline(always)]
pub fn pred(n: usize) -> usize {
    if n == 0 { 0 } else { n - 1 }
}

/// `min (k + 1) n1`.
#[inline(always)]
pub fn min_succ(k: usize, n1: usize) -> usize {
    if k < n1 { k + 1 } else { n1 }
}

/// `typeChain` (`IR.lean:219`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn type_chain(v: &Var, cs: &Vec<(Name, Code)>) -> Code {
    if cs.len() == 0 {
        return Code::Halt;
    }
    let mut i = cs.len() - 1;
    let mut out = clone_code(&cs[i].1);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i < cs.len(),
        decreases i
    ))]
    while i > 0 {
        i -= 1;
        out = Code::TypeIs(
            clone_var(v),
            clone_name(&cs[i].0),
            Box::new(clone_code(&cs[i].1)),
            Box::new(out),
        );
    }
    out
}
