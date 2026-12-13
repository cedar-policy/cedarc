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

//! `CedarcSpec/Exec/DecisionPath.lean` (68-323): the decision-only program.
//!
//! `profile` and its mutual forms add to an accumulator (`profile_into m acc` is
//! `acc ++ profile m`), and so does `mflat` (`mflat_into`). `saving` and `covers` return
//! `Overflow` when a sum or product does not fit in a `usize`. `sortByCost` is `merge_sort`
//! at the comparator `CostLe` on the items paired with their `blockCost`; it returns the
//! error of a block that does not assemble, where the Lean cost is 0.
//!
//! `branchTree` and `branchFall` are ported at their only instance (`pol = (·.2.1)`,
//! `allow = allowOf`, `stops = stops`, the `Phase` of `DecisionPhase`). `splitBranch`,
//! `rawBranch` and `splitFall S` are `split_tree` at the `Split` instances `BranchSplit`,
//! `RawSplit` and `FallSplit` (which owns a copy of `S`). The key of `groupByKey` in
//! `classList` is `classKey` of the action's items (`class_keys`, `Class` instance
//! `ActionKeyClass`). `codeOf` lowers with `DecisionLower` (`code_in` and `code` both
//! `DecisionPath.block`).

use crate::assemble::asm;
use crate::clone::clone_uid;
use crate::compiler::{all_ann_is, anns, dead_everywhere};
use crate::err::CompileErr;
use crate::ir::Code;
use crate::irhelp::*;
use crate::restrict::{clone_mexpr, pick, restrict};
use crate::schedule::{Phase, run_forbids, run_permits};
use crate::simplify::merge_action;
use crate::sort::{Le, merge_sort};
use crate::structure::{allow_of, ann_ff, class_keep, decision_block, safe_item, stops};
use crate::tree::*;
use crate::types::*;
use alloc::boxed::Box;
use alloc::rc::Rc;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The profile of a node: dead everywhere, `true` everywhere, `false` everywhere.
pub type Prof = (bool, bool, bool);

/// `xs.all annFF`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn all_ann_ff(xs: &Vec<Ann>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        if !ann_ff(&xs[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// `restrictItem` (`DecisionPath.lean:84`).
pub fn restrict_item(keep: &Vec<bool>, it: &Item) -> Option<Item> {
    if all_ann_ff(&pick(keep, anns(&it.typing))) {
        None
    } else {
        Some(Item {
            pos: it.pos,
            policy: Rc::clone(&it.policy),
            typing: Rc::new(restrict(keep, &it.typing)),
        })
    }
}

/// `refineItem` (`DecisionPath.lean:90`).
pub fn refine_item(keep: &Vec<bool>, _genvs: &Vec<Env>, it: &Item) -> Option<Item> {
    restrict_item(keep, it)
}

/// `nodeProfile` (`DecisionPath.lean:96`).
pub fn node_profile(m: &MTypedExpr) -> Prof {
    (
        dead_everywhere(m),
        all_ann_is(true, anns(m)),
        all_ann_is(false, anns(m)),
    )
}

/// `acc ++ profile m` (`DecisionPath.lean:103`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases m))]
pub fn profile_into(m: &MTypedExpr, acc: Vec<Prof>) -> Vec<Prof> {
    let mut acc = acc;
    acc.push(node_profile(m));
    match m {
        MTypedExpr::Lit(_, _) => acc,
        MTypedExpr::Var(_, _) => acc,
        MTypedExpr::Ite(a, b, c, _) => profile_into(c, profile_into(b, profile_into(a, acc))),
        MTypedExpr::And(a, b, _) => profile_into(b, profile_into(a, acc)),
        MTypedExpr::Or(a, b, _) => profile_into(b, profile_into(a, acc)),
        MTypedExpr::BinaryApp(_, a, b, _) => profile_into(b, profile_into(a, acc)),
        MTypedExpr::UnaryApp(_, a, _) => profile_into(a, acc),
        MTypedExpr::GetAttr(a, _, _) => profile_into(a, acc),
        MTypedExpr::HasAttr(a, _, _) => profile_into(a, acc),
        MTypedExpr::ExtHasAttr(a, _, _, _) => profile_into(a, acc),
        MTypedExpr::Set(xs, _) => profile_list_into(xs, acc),
        MTypedExpr::Call(_, xs, _) => profile_list_into(xs, acc),
        MTypedExpr::Record(axs, _) => profile_rec_into(axs, acc),
    }
}

/// `acc ++ profileList xs` (`DecisionPath.lean:113`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases xs))]
pub fn profile_list_into(xs: &Vec<MTypedExpr>, acc: Vec<Prof>) -> Vec<Prof> {
    let mut acc = acc;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        proof! { assert(decreases_to!(xs => xs[i as int])); }
        acc = profile_into(&xs[i], acc);
        i += 1;
    }
    acc
}

/// `acc ++ profileRec axs` (`DecisionPath.lean:117`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases axs))]
pub fn profile_rec_into(axs: &Vec<(Vec<u8>, MTypedExpr)>, acc: Vec<Prof>) -> Vec<Prof> {
    let mut acc = acc;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= axs.len(),
        decreases axs.len() - i
    ))]
    while i < axs.len() {
        proof! { assert(decreases_to!(axs => axs[i as int].1)); }
        acc = profile_into(&axs[i].1, acc);
        i += 1;
    }
    acc
}

/// `profile` (`DecisionPath.lean:103`).
pub fn profile(m: &MTypedExpr) -> Vec<Prof> {
    profile_into(m, Vec::new())
}

/// `classKey` (`DecisionPath.lean:129`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn class_key(its: &Vec<Item>) -> Vec<(usize, bool, Vec<Prof>)> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= its.len(),
        decreases its.len() - i
    ))]
    while i < its.len() {
        out.push((its[i].pos, safe_item(&its[i]), profile(&its[i].typing)));
        i += 1;
    }
    out
}

/// `acc ++ mflat m` (`DecisionPath.lean:142`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases m))]
pub fn mflat_into(m: &MTypedExpr, acc: Vec<MTypedExpr>) -> Vec<MTypedExpr> {
    match m {
        MTypedExpr::And(a, b, _) => mflat_into(b, mflat_into(a, acc)),
        _ => {
            let mut acc = acc;
            acc.push(clone_mexpr(m));
            acc
        }
    }
}

/// `mflat` (`DecisionPath.lean:142`).
pub fn mflat(m: &MTypedExpr) -> Vec<MTypedExpr> {
    mflat_into(m, Vec::new())
}

/// `p :: a :: r :: mflat c`.
pub fn conj4(p: &MTypedExpr, a: &MTypedExpr, r: &MTypedExpr, c: &MTypedExpr) -> Vec<MTypedExpr> {
    let mut acc = Vec::new();
    acc.push(clone_mexpr(p));
    acc.push(clone_mexpr(a));
    acc.push(clone_mexpr(r));
    mflat_into(c, acc)
}

/// `conjunctsM` at `.and r c _`, under `p` and `a`.
pub fn conjuncts_r(p: &MTypedExpr, a: &MTypedExpr, y: &MTypedExpr) -> Vec<MTypedExpr> {
    match y {
        MTypedExpr::And(r, c, _) => conj4(p, a, r, c),
        _ => Vec::new(),
    }
}

/// `conjunctsM` at `.and a (.and r c _) _`, under `p`.
pub fn conjuncts_a(p: &MTypedExpr, x: &MTypedExpr) -> Vec<MTypedExpr> {
    match x {
        MTypedExpr::And(a, y, _) => conjuncts_r(p, a, y),
        _ => Vec::new(),
    }
}

/// `conjunctsM` (`DecisionPath.lean:148`).
pub fn conjuncts_m(m: &MTypedExpr) -> Vec<MTypedExpr> {
    match m {
        MTypedExpr::And(p, x, _) => conjuncts_a(p, x),
        _ => Vec::new(),
    }
}

/// `keptConj` (`DecisionPath.lean:154`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn kept_conj(it: &Item) -> Vec<bool> {
    let cs = conjuncts_m(&it.typing);
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= cs.len(),
        decreases cs.len() - i
    ))]
    while i < cs.len() {
        out.push(!all_ann_is(true, anns(&cs[i])));
        i += 1;
    }
    out
}

/// `saved` (`DecisionPath.lean:160`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn saved(ko: &Vec<bool>, ks: &Vec<bool>) -> usize {
    let mut n: usize = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ko.len(), n <= i,
        decreases ko.len() - i
    ))]
    while i < ko.len() && i < ks.len() && !ks[i] {
        if ko[i] {
            n += 1;
        }
        i += 1;
    }
    n
}

/// `saving` (`DecisionPath.lean:168`). `Overflow` if `3 * saved …` does not fit in a `usize`.
pub fn saving(o: &Option<Item>, s: &Option<Item>) -> Result<usize, CompileErr> {
    match o {
        None => Ok(0),
        Some(o) => match s {
            None => Ok(3),
            Some(s) => {
                let n = saved(&kept_conj(o), &kept_conj(s));
                if n > usize::MAX / 3 {
                    Err(CompileErr::Overflow)
                } else {
                    Ok(3 * n)
                }
            }
        },
    }
}

/// A copy of an optional item.
pub fn clone_opt_item(x: &Option<Item>) -> Option<Item> {
    match x {
        None => None,
        Some(it) => Some(clone_item(it)),
    }
}

/// `(z.filter (allowOf ·.1 == a)).map fun x => (some x.1, x.2)` on `z = L.zip l`, added
/// to `out`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn exec_with_effect(
    a: bool,
    ll: &Vec<Item>,
    l: &Vec<Option<Item>>,
    out: Vec<(Option<Item>, Option<Item>)>,
) -> Vec<(Option<Item>, Option<Item>)> {
    let mut out = out;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ll.len(),
        decreases ll.len() - i
    ))]
    while i < ll.len() && i < l.len() {
        if allow_of(&ll[i]) == a {
            out.push((Some(clone_item(&ll[i])), clone_opt_item(&l[i])));
        }
        i += 1;
    }
    out
}

/// `execOrder` (`DecisionPath.lean:175`).
pub fn exec_order(ll: &Vec<Item>, l: &Vec<Option<Item>>) -> Vec<(Option<Item>, Option<Item>)> {
    exec_with_effect(true, ll, l, exec_with_effect(false, ll, l, Vec::new()))
}

/// `covers` (`DecisionPath.lean:183`). `Overflow` if the running sum does not fit in a
/// `usize`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn covers(
    tc: usize,
    xs: &Vec<(Option<Item>, Option<Item>)>,
    acc: usize,
) -> Result<bool, CompileErr> {
    let mut acc = acc;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        let s = match saving(&xs[i].0, &xs[i].1) {
            Ok(s) => s,
            Err(e) => return Err(e),
        };
        if acc > usize::MAX - s {
            return Err(CompileErr::Overflow);
        }
        acc += s;
        if !(is_none_item(&xs[i].0) || tc <= acc) {
            return Ok(false);
        }
        i += 1;
    }
    Ok(tc <= acc)
}

/// `Option.isNone` on an item.
pub fn is_none_item(x: &Option<Item>) -> bool {
    match x {
        None => true,
        Some(_) => false,
    }
}

/// `pays` (`DecisionPath.lean:191`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn pays(ll: &Vec<Item>, grp: &Vec<Group>) -> Result<bool, CompileErr> {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= grp.len(),
        decreases grp.len() - k
    ))]
    while k < grp.len() {
        let tc = match test_cost(k, grp.len()) {
            Ok(c) => c,
            Err(e) => return Err(e),
        };
        match covers(tc, &exec_order(ll, &grp[k].1), 0) {
            Ok(true) => {}
            Ok(false) => return Ok(false),
            Err(e) => return Err(e),
        }
        k += 1;
    }
    Ok(true)
}

/// `blockCost` (`DecisionPath.lean:196`). `Err` where the block does not assemble (the Lean
/// cost is then 0).
pub fn block_cost(it: &Item) -> Result<usize, CompileErr> {
    match asm(Vec::new(), 0, &decision_block(it)) {
        Ok(r) => Ok(r.1.len()),
        Err(e) => Err(e),
    }
}

/// An item with its `blockCost`.
pub type Costed = (usize, Item);

/// The comparator of `sortByCost` on items with their costs: `blockCost a ≤ blockCost b`.
pub struct CostLe;

impl Le<Costed> for CostLe {
    fn le(&self, x: &Costed, y: &Costed) -> bool {
        x.0 <= y.0
    }
    fn dup(&self, x: &Costed) -> Costed {
        (x.0, clone_item(&x.1))
    }
}

/// `L.map fun it => (blockCost it, it)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn with_costs(l: &Vec<Item>) -> Result<Vec<Costed>, CompileErr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= l.len(),
        decreases l.len() - i
    ))]
    while i < l.len() {
        match block_cost(&l[i]) {
            Ok(c) => out.push((c, clone_item(&l[i]))),
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(out)
}

/// `xs.map (·.2)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn costed_items(xs: &Vec<Costed>) -> Vec<Item> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        out.push(clone_item(&xs[i].1));
        i += 1;
    }
    out
}

/// `sortByCost` (`DecisionPath.lean:207`): `merge_sort` on the items with their costs, so that
/// each cost is computed once.
pub fn sort_by_cost(l: &Vec<Item>) -> Result<Vec<Item>, CompileErr> {
    match with_costs(l) {
        Ok(xs) => Ok(costed_items(&merge_sort(&CostLe, &xs))),
        Err(e) => Err(e),
    }
}

/// The `allow` and `stops` of the decision program: `allowOf` and `stops`.
pub struct DecisionPhase;

impl Phase for DecisionPhase {
    fn allow(&self, it: &Item) -> bool {
        allow_of(it)
    }
    fn stops(&self, it: &Item) -> bool {
        stops(it)
    }
}

/// `branchTree (·.2.1) allowOf stops` (`DecisionPath.lean:214`).
pub fn branch_tree(envs: &Vec<Env>, l: &Vec<Item>) -> Result<Tree, CompileErr> {
    match phase_tree(envs, &pin_vars(), &run_forbids(&DecisionPhase, l)) {
        Ok(f) => match phase_tree(envs, &pin_vars(), &run_permits(&DecisionPhase, l)) {
            Ok(p) => Ok(Tree::Seq(
                Box::new(f),
                Box::new(Tree::Seq(Box::new(p), Box::new(Tree::Halt))),
            )),
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    }
}

/// `branchFall (·.2.1) allowOf stops` (`DecisionPath.lean:222`).
pub fn branch_fall(envs: &Vec<Env>, l: &Vec<Item>) -> Result<Tree, CompileErr> {
    match phase_tree(envs, &pin_vars(), &run_forbids(&DecisionPhase, l)) {
        Ok(f) => match phase_tree(envs, &pin_vars(), &run_permits(&DecisionPhase, l)) {
            Ok(p) => Ok(Tree::Seq(Box::new(f), Box::new(p))),
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    }
}

/// The `base`, `refine` and `pays` of `splitBranch` (`DecisionPath.lean:228`).
pub struct BranchSplit;

impl Split for BranchSplit {
    fn base(&self, envs: &Vec<Env>, l: &Vec<Item>) -> Result<Tree, CompileErr> {
        match sort_by_cost(l) {
            Ok(s) => branch_tree(envs, &s),
            Err(e) => Err(e),
        }
    }
    fn refine(
        &self,
        keep: &Vec<bool>,
        genvs: &Vec<Env>,
        it: &Item,
    ) -> Result<Option<Item>, CompileErr> {
        Ok(refine_item(keep, genvs, it))
    }
    fn pays(&self, l: &Vec<Item>, grp: &Vec<Group>) -> Result<bool, CompileErr> {
        pays(l, grp)
    }
}

/// `splitBranch splitVars` (`DecisionPath.lean:228`).
pub fn split_branch(envs: &Vec<Env>, l: &Vec<Item>) -> Result<Tree, CompileErr> {
    split_tree(&BranchSplit, &split_vars(), 0, envs, l)
}

/// `all.filterMap (restrictItem keep)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn restrict_items(keep: &Vec<bool>, all: &Vec<Item>) -> Vec<Item> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= all.len(),
        decreases all.len() - i
    ))]
    while i < all.len() {
        match restrict_item(keep, &all[i]) {
            Some(it) => out.push(it),
            None => {}
        }
        i += 1;
    }
    out
}

/// `perAction` (`DecisionPath.lean:234`). `[a].contains` is `class_keep` on `[a]`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn per_action(envs: &Vec<Env>, all: &Vec<Item>) -> Vec<(Uid, Vec<Item>)> {
    let acts = env_actions(envs);
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= acts.len(),
        decreases acts.len() - i
    ))]
    while i < acts.len() {
        let keep = class_keep(envs, &singleton_uid(clone_uid(&acts[i])));
        out.push((clone_uid(&acts[i]), restrict_items(&keep, all)));
        i += 1;
    }
    out
}

/// `g.map Prod.fst`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn class_uids(g: &Vec<(Uid, Vec<Item>)>) -> Vec<Uid> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= g.len(),
        decreases g.len() - i
    ))]
    while i < g.len() {
        out.push(clone_uid(&g[i].0));
        i += 1;
    }
    out
}

/// `classItems` (`DecisionPath.lean:242`).
pub fn class_items(envs: &Vec<Env>, all: &Vec<Item>, g: &Vec<(Uid, Vec<Item>)>) -> Vec<Item> {
    if g.len() == 1 {
        clone_items(&g[0].1)
    } else {
        restrict_items(&class_keep(envs, &class_uids(g)), all)
    }
}

/// A copy of a list of profiles.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn clone_profs(xs: &Vec<Prof>) -> Vec<Prof> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        let p = &xs[i];
        out.push((p.0, p.1, p.2));
        i += 1;
    }
    out
}

/// `==` on `Bool × Bool × Bool`.
pub fn prof_eq(a: &Prof, b: &Prof) -> bool {
    a.0 == b.0 && a.1 == b.1 && a.2 == b.2
}

/// `==` on `List (Bool × Bool × Bool)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn profs_eq(a: &Vec<Prof>, b: &Vec<Prof>) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(), a.len() == b.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        if !prof_eq(&a[i], &b[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// The key of `classKey`.
pub type ClassKey = Vec<(usize, bool, Vec<Prof>)>;

/// A copy of a class key.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn clone_class_key(k: &ClassKey) -> ClassKey {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= k.len(),
        decreases k.len() - i
    ))]
    while i < k.len() {
        let e = &k[i];
        out.push((e.0, e.1, clone_profs(&e.2)));
        i += 1;
    }
    out
}

/// `==` on `List (Nat × Bool × List (Bool × Bool × Bool))`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn class_key_eq(a: &ClassKey, b: &ClassKey) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(), a.len() == b.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        let x = &a[i];
        let y = &b[i];
        if !(x.0 == y.0 && x.1 == y.1 && profs_eq(&x.2, &y.2)) {
            return false;
        }
        i += 1;
    }
    true
}

/// A copy of an action with its items.
pub fn clone_action_items(x: &(Uid, Vec<Item>)) -> (Uid, Vec<Item>) {
    (clone_uid(&x.0), clone_items(&x.1))
}

/// A copy of a class of actions with their items.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn clone_action_class(g: &Vec<(Uid, Vec<Item>)>) -> Vec<(Uid, Vec<Item>)> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= g.len(),
        decreases g.len() - i
    ))]
    while i < g.len() {
        out.push(clone_action_items(&g[i]));
        i += 1;
    }
    out
}

/// The key equality and the copies `groupByKey` needs in `classList`.
pub struct ActionKeyClass;

impl Class<ClassKey, (Uid, Vec<Item>)> for ActionKeyClass {
    fn key_eq(&self, a: &ClassKey, b: &ClassKey) -> bool {
        class_key_eq(a, b)
    }
    fn dup_key(&self, k: &ClassKey) -> ClassKey {
        clone_class_key(k)
    }
    fn dup(&self, x: &(Uid, Vec<Item>)) -> (Uid, Vec<Item>) {
        clone_action_items(x)
    }
}

/// The `size` of `largestLast` in `classList`: the number of actions of a class.
pub struct ActionClassSize;

impl SizeOf<(ClassKey, Vec<(Uid, Vec<Item>)>)> for ActionClassSize {
    fn size(&self, x: &(ClassKey, Vec<(Uid, Vec<Item>)>)) -> usize {
        x.1.len()
    }
    fn dup(&self, x: &(ClassKey, Vec<(Uid, Vec<Item>)>)) -> (ClassKey, Vec<(Uid, Vec<Item>)>) {
        (clone_class_key(&x.0), clone_action_class(&x.1))
    }
}

/// The keys of `groupByKey` in `classList`: `classKey p.2` for each `p`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn class_keys(ps: &Vec<(Uid, Vec<Item>)>) -> Vec<ClassKey> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ps.len(),
        decreases ps.len() - i
    ))]
    while i < ps.len() {
        out.push(class_key(&ps[i].1));
        i += 1;
    }
    out
}

/// `gs.map (·.2)` on the classes of `classList`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn class_groups(gs: &Vec<(ClassKey, Vec<(Uid, Vec<Item>)>)>) -> Vec<Vec<(Uid, Vec<Item>)>> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= gs.len(),
        decreases gs.len() - i
    ))]
    while i < gs.len() {
        out.push(clone_action_class(&gs[i].1));
        i += 1;
    }
    out
}

/// `classList` (`DecisionPath.lean:249`).
pub fn class_list(envs: &Vec<Env>, all: &Vec<Item>) -> Vec<Vec<(Uid, Vec<Item>)>> {
    let pa = per_action(envs, all);
    let keys = class_keys(&pa);
    let gs = group_by_key(&ActionKeyClass, &keys, &pa);
    class_groups(&largest_last(&ActionClassSize, &gs))
}

/// `xs.all fun a => !annFF a`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn no_ann_ff(xs: &Vec<Ann>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        if ann_ff(&xs[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// `hoistable` (`DecisionPath.lean:275`).
pub fn hoistable(it: &Item) -> bool {
    no_ann_ff(anns(&it.typing)) && !stops(it) && !allow_of(it)
}

/// `l.all fun o => !allowOf o || o.1 ≤ n`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn permits_before(l: &Vec<Item>, n: usize) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= l.len(),
        decreases l.len() - i
    ))]
    while i < l.len() {
        if !(!allow_of(&l[i]) || l[i].pos <= n) {
            return false;
        }
        i += 1;
    }
    true
}

/// `leaves.all fun l => l.all fun o => !allowOf o || o.1 ≤ n`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn permits_before_all(leaves: &Vec<Vec<Item>>, n: usize) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= leaves.len(),
        decreases leaves.len() - i
    ))]
    while i < leaves.len() {
        if !permits_before(&leaves[i], n) {
            return false;
        }
        i += 1;
    }
    true
}

/// `hoistableLast` (`DecisionPath.lean:282`).
pub fn hoistable_last(leaves: &Vec<Vec<Item>>, it: &Item) -> bool {
    no_ann_ff(anns(&it.typing)) && !stops(it) && allow_of(it) && permits_before_all(leaves, it.pos)
}

/// `codeKey` (`DecisionPath.lean:288`).
pub fn code_key(it: &Item) -> (bool, Vec<Prof>) {
    (safe_item(it), profile(&it.typing))
}

/// `==` on `Bool × List (Bool × Bool × Bool)`.
pub fn code_key_eq(a: &(bool, Vec<Prof>), b: &(bool, Vec<Prof>)) -> bool {
    a.0 == b.0 && profs_eq(&a.1, &b.1)
}

/// The `base`, `refine` and `pays` of `rawBranch` (`DecisionPath.lean:292`).
pub struct RawSplit;

impl Split for RawSplit {
    fn base(&self, envs: &Vec<Env>, l: &Vec<Item>) -> Result<Tree, CompileErr> {
        Ok(Tree::Leaf(clone_envs(envs), clone_items(l)))
    }
    fn refine(
        &self,
        keep: &Vec<bool>,
        genvs: &Vec<Env>,
        it: &Item,
    ) -> Result<Option<Item>, CompileErr> {
        Ok(refine_item(keep, genvs, it))
    }
    fn pays(&self, l: &Vec<Item>, grp: &Vec<Group>) -> Result<bool, CompileErr> {
        pays(l, grp)
    }
}

/// `rawBranch splitVars` (`DecisionPath.lean:292`).
pub fn raw_branch(envs: &Vec<Env>, l: &Vec<Item>) -> Result<Tree, CompileErr> {
    split_tree(&RawSplit, &split_vars(), 0, envs, l)
}

/// `(cs.map fun g => rawBranch splitVars (envsOf envs (g.map Prod.fst)) (classItems envs all
/// g)).flatMap leafItems`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn class_leaves(
    envs: &Vec<Env>,
    all: &Vec<Item>,
    cs: &Vec<Vec<(Uid, Vec<Item>)>>,
) -> Result<Vec<Vec<Item>>, CompileErr> {
    let mut acc = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= cs.len(),
        decreases cs.len() - i
    ))]
    while i < cs.len() {
        match raw_branch(
            &envs_of(envs, &class_uids(&cs[i])),
            &class_items(envs, all, &cs[i]),
        ) {
            Ok(t) => acc = leaf_items_into(&t, acc),
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(acc)
}

/// `l.any fun it => it.1 == n && codeKey it == k`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn leaf_has(l: &Vec<Item>, n: usize, k: &(bool, Vec<Prof>)) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= l.len(),
        decreases l.len() - i
    ))]
    while i < l.len() {
        if l[i].pos == n && code_key_eq(&code_key(&l[i]), k) {
            return true;
        }
        i += 1;
    }
    false
}

/// `leaves.all fun l => l.any fun it => it.1 == a.1 && codeKey it == codeKey a`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn in_every_leaf(leaves: &Vec<Vec<Item>>, a: &Item) -> bool {
    let k = code_key(a);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= leaves.len(),
        decreases leaves.len() - i
    ))]
    while i < leaves.len() {
        if !leaf_has(&leaves[i], a.pos, &k) {
            return false;
        }
        i += 1;
    }
    true
}

/// `(all.filter fun a => (hoistable a || hoistableLast leaves a) && …).map (·.1)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn shared_in(leaves: &Vec<Vec<Item>>, all: &Vec<Item>) -> Vec<usize> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= all.len(),
        decreases all.len() - i
    ))]
    while i < all.len() {
        if (hoistable(&all[i]) || hoistable_last(leaves, &all[i])) && in_every_leaf(leaves, &all[i])
        {
            out.push(all[i].pos);
        }
        i += 1;
    }
    out
}

/// `sharedPositions` (`DecisionPath.lean:298`).
pub fn shared_positions(
    envs: &Vec<Env>,
    all: &Vec<Item>,
    cs: &Vec<Vec<(Uid, Vec<Item>)>>,
) -> Result<Vec<usize>, CompileErr> {
    if cs.len() < 2 {
        Ok(Vec::new())
    } else {
        match class_leaves(envs, all, cs) {
            Ok(leaves) => Ok(shared_in(&leaves, all)),
            Err(e) => Err(e),
        }
    }
}

/// `List.contains s n` on positions.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn positions_contain(s: &Vec<usize>, n: usize) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= s.len(),
        decreases s.len() - i
    ))]
    while i < s.len() {
        if s[i] == n {
            return true;
        }
        i += 1;
    }
    false
}

/// `l.filter fun it => S.contains it.1 == b`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn at_positions(b: bool, s: &Vec<usize>, l: &Vec<Item>) -> Vec<Item> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= l.len(),
        decreases l.len() - i
    ))]
    while i < l.len() {
        if positions_contain(s, l[i].pos) == b {
            out.push(clone_item(&l[i]));
        }
        i += 1;
    }
    out
}

/// The `base`, `refine` and `pays` of `splitFall S` (`DecisionPath.lean:307`).
pub struct FallSplit {
    pub s: Vec<usize>,
}

impl Split for FallSplit {
    fn base(&self, envs: &Vec<Env>, l: &Vec<Item>) -> Result<Tree, CompileErr> {
        match sort_by_cost(&at_positions(false, &self.s, l)) {
            Ok(s) => branch_fall(envs, &s),
            Err(e) => Err(e),
        }
    }
    fn refine(
        &self,
        keep: &Vec<bool>,
        genvs: &Vec<Env>,
        it: &Item,
    ) -> Result<Option<Item>, CompileErr> {
        Ok(refine_item(keep, genvs, it))
    }
    fn pays(&self, l: &Vec<Item>, grp: &Vec<Group>) -> Result<bool, CompileErr> {
        pays(l, grp)
    }
}

/// `splitFall S splitVars` (`DecisionPath.lean:307`), with `S` in `sp`.
pub fn split_fall(sp: &FallSplit, envs: &Vec<Env>, l: &Vec<Item>) -> Result<Tree, CompileErr> {
    split_tree(sp, &split_vars(), 0, envs, l)
}

/// `cs.map fun g => (g.map Prod.fst, splitFall S splitVars (envsOf envs (g.map Prod.fst))
/// (classItems envs all g))`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn fall_classes(
    envs: &Vec<Env>,
    all: &Vec<Item>,
    sp: &FallSplit,
    cs: &Vec<Vec<(Uid, Vec<Item>)>>,
) -> Result<Vec<(Vec<Uid>, Tree)>, CompileErr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= cs.len(),
        decreases cs.len() - i
    ))]
    while i < cs.len() {
        let us = class_uids(&cs[i]);
        match split_fall(sp, &envs_of(envs, &us), &class_items(envs, all, &cs[i])) {
            Ok(t) => out.push((us, t)),
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(out)
}

/// `factoredTree` (`DecisionPath.lean:314`).
pub fn factored_tree(
    envs: &Vec<Env>,
    all: &Vec<Item>,
    s: &Vec<usize>,
    cs: &Vec<Vec<(Uid, Vec<Item>)>>,
) -> Result<Tree, CompileErr> {
    let h = at_positions(true, s, all);
    let sp = FallSplit {
        s: crate::full_path::clone_positions(s),
    };
    match phase_tree(envs, &pin_vars(), &run_forbids(&DecisionPhase, &h)) {
        Ok(f) => match fall_classes(envs, all, &sp, cs) {
            Ok(ts) => match phase_tree(envs, &pin_vars(), &run_permits(&DecisionPhase, &h)) {
                Ok(p) => Ok(Tree::Seq(
                    Box::new(f),
                    Box::new(Tree::Seq(
                        Box::new(Tree::Action(ts)),
                        Box::new(Tree::Seq(Box::new(p), Box::new(Tree::Halt))),
                    )),
                )),
                Err(e) => Err(e),
            },
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    }
}

/// `cs.map fun g => (g.map Prod.fst, splitBranch splitVars (envsOf envs (g.map Prod.fst))
/// (classItems envs all g))`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn branch_classes(
    envs: &Vec<Env>,
    all: &Vec<Item>,
    cs: &Vec<Vec<(Uid, Vec<Item>)>>,
) -> Result<Vec<(Vec<Uid>, Tree)>, CompileErr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= cs.len(),
        decreases cs.len() - i
    ))]
    while i < cs.len() {
        let us = class_uids(&cs[i]);
        match split_branch(&envs_of(envs, &us), &class_items(envs, all, &cs[i])) {
            Ok(t) => out.push((us, t)),
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(out)
}

/// `decisionTree` (`DecisionPath.lean:326`).
pub fn decision_tree(envs: &Vec<Env>, all: &Vec<Item>) -> Result<Tree, CompileErr> {
    let cs = class_list(envs, all);
    match shared_positions(envs, all, &cs) {
        Ok(s) => {
            if s.len() == 0 {
                match branch_classes(envs, all, &cs) {
                    Ok(ts) => Ok(Tree::Action(ts)),
                    Err(e) => Err(e),
                }
            } else {
                factored_tree(envs, all, &s, &cs)
            }
        }
        Err(e) => Err(e),
    }
}

/// The `codeIn` and `code` of `lowerTree` in `codeOf`: `fun _ => block` and `block`.
pub struct DecisionLower;

impl Lower for DecisionLower {
    fn code_in(&self, _us: &Vec<Uid>, it: &Item) -> Result<Code, CompileErr> {
        Ok(decision_block(it))
    }
    fn code(&self, it: &Item) -> Result<Code, CompileErr> {
        Ok(decision_block(it))
    }
}

/// `lowerItems` (`DecisionPath.lean`): the code of the dispatch tree, before any level 3 step.
pub fn lower_items(envs: &Vec<Env>, items: &Vec<Item>) -> Result<Code, CompileErr> {
    match decision_tree(envs, items) {
        Ok(t) => lower_tree(&DecisionLower, None, &t),
        Err(e) => Err(e),
    }
}

/// `codeOfItems` (`DecisionPath.lean:334`).
pub fn code_of_items(envs: &Vec<Env>, items: &Vec<Item>) -> Result<Code, CompileErr> {
    match lower_items(envs, items) {
        Ok(c) => Ok(merge_action(c)),
        Err(e) => Err(e),
    }
}

/// `codeOf` (`DecisionPath.lean:341`).
pub fn code_of(envs: &Vec<Env>, pm: Vec<(Policy, MTypedExpr)>) -> Result<Code, CompileErr> {
    match index(0, pm) {
        Ok(items) => code_of_items(envs, &items),
        Err(e) => Err(e),
    }
}
