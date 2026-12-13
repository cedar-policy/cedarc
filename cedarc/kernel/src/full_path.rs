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

//! `CedarcSpec/Exec/FullPath.lean` (53-147): the full program, through a dispatch tree.
//!
//! The key of `groupByKey` in `actionClasses` is the vector of the positions of the items
//! that may hold for an action (`action_keys`). `splitFull` is `split_tree` at `FullSplit`
//! (`base`: `indexTree` on `pinVars`, `refine`: `liveRefine`, `pays`: `pays_full`), and
//! `arrange` is ported at its only instance, `fullBlock` and `classBlock envs` of `codeOf`,
//! as the `Lower` of `FullLower`, which holds a copy of the environments.
//!
//! The `_sa` functions take `sa`: `Some(acts)` when every environment has the actions `acts`
//! (`full_prog`, on `environments schema`). Then `mayHold envs a it` is `envs` having `a` and
//! `actionHolds acts a`, so the scan of `envs` runs once per action instead of once per action
//! and item. `None` runs `mayHold` as written.

use crate::action_holds::{action_holds, has_action, may_hold};
use crate::clone::*;
use crate::compiler::{ann_is, anns};
use crate::cost::{live_for, pays_full};
use crate::err::CompileErr;
use crate::ir::Code;
use crate::irhelp::*;
use crate::schedule::schedule;
use crate::structure::{class_block, full_block};
use crate::tree::*;
use crate::types::*;
use alloc::boxed::Box;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `Mode` (`FullPath.lean:69`).
pub enum Mode {
    Plain,
    Dispatch,
}

/// `anyAction` (`FullPath.lean:75`).
pub fn any_action(p: &Policy) -> bool {
    match &p.action_scope {
        ActionScope::ActionScope(Scope::Any) => true,
        _ => false,
    }
}

/// A copy of a vector of positions.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn clone_positions(xs: &Vec<usize>) -> Vec<usize> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        out.push(xs[i]);
        i += 1;
    }
    out
}

/// `==` on `List Nat`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn positions_eq(a: &Vec<usize>, b: &Vec<usize>) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(), a.len() == b.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// The key equality and the copies `groupByKey` needs on actions keyed by positions.
pub struct ActionClass;

impl Class<Vec<usize>, Uid> for ActionClass {
    fn key_eq(&self, a: &Vec<usize>, b: &Vec<usize>) -> bool {
        positions_eq(a, b)
    }
    fn dup_key(&self, k: &Vec<usize>) -> Vec<usize> {
        clone_positions(k)
    }
    fn dup(&self, x: &Uid) -> Uid {
        clone_uid(x)
    }
}

/// The `size` of `largestLast` in `actionClasses`: the number of actions of a class.
pub struct ClassSize;

impl SizeOf<(Vec<usize>, Vec<Uid>)> for ClassSize {
    fn size(&self, x: &(Vec<usize>, Vec<Uid>)) -> usize {
        x.1.len()
    }
    fn dup(&self, x: &(Vec<usize>, Vec<Uid>)) -> (Vec<usize>, Vec<Uid>) {
        (clone_positions(&x.0), clone_uids(&x.1))
    }
}

/// `(items.filter (mayHold envs a)).map (·.1)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn may_hold_positions(envs: &Vec<Env>, a: &Uid, items: &Vec<Item>) -> Vec<usize> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= items.len(),
        decreases items.len() - i
    ))]
    while i < items.len() {
        if may_hold(envs, a, &items[i].policy) {
            out.push(items[i].pos);
        }
        i += 1;
    }
    out
}

/// `(items.filter fun it => actionHolds shared a it.2.1.actionScope).map (·.1)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn holds_positions(shared: &Vec<ActsEntry>, a: &Uid, items: &Vec<Item>) -> Vec<usize> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= items.len(),
        decreases items.len() - i
    ))]
    while i < items.len() {
        if action_holds(shared, a, &items[i].policy.action_scope) {
            out.push(items[i].pos);
        }
        i += 1;
    }
    out
}

/// The key of `a` in `actionClasses`, `(items.filter (mayHold envs a)).map (·.1)`.
pub fn action_key(
    envs: &Vec<Env>,
    sa: Option<&Vec<ActsEntry>>,
    a: &Uid,
    items: &Vec<Item>,
) -> Vec<usize> {
    match sa {
        None => may_hold_positions(envs, a, items),
        Some(shared) => {
            if has_action(envs, a) {
                holds_positions(shared, a, items)
            } else {
                Vec::new()
            }
        }
    }
}

/// The keys of `groupByKey` in `actionClasses`, one per action of `acts`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn action_keys(
    envs: &Vec<Env>,
    sa: Option<&Vec<ActsEntry>>,
    acts: &Vec<Uid>,
    items: &Vec<Item>,
) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= acts.len(),
        decreases acts.len() - i
    ))]
    while i < acts.len() {
        out.push(action_key(envs, sa, &acts[i], items));
        i += 1;
    }
    out
}

/// `gs.map (·.2)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn class_actions(gs: &Vec<(Vec<usize>, Vec<Uid>)>) -> Vec<Vec<Uid>> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= gs.len(),
        decreases gs.len() - i
    ))]
    while i < gs.len() {
        out.push(clone_uids(&gs[i].1));
        i += 1;
    }
    out
}

/// `actionClasses` (`FullPath.lean:82`).
pub fn action_classes(envs: &Vec<Env>, items: &Vec<Item>) -> Vec<Vec<Uid>> {
    action_classes_sa(envs, None, items)
}

/// `actionClasses`, with `sa` as in the module comment.
pub fn action_classes_sa(
    envs: &Vec<Env>,
    sa: Option<&Vec<ActsEntry>>,
    items: &Vec<Item>,
) -> Vec<Vec<Uid>> {
    let acts = env_actions(envs);
    let keys = action_keys(envs, sa, &acts, items);
    let gs = group_by_key(&ActionClass, &keys, &acts);
    class_actions(&largest_last(&ClassSize, &gs))
}

/// `us.any (mayHold envs · it)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn any_may_hold(envs: &Vec<Env>, us: &Vec<Uid>, p: &Policy) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= us.len(),
        decreases us.len() - i
    ))]
    while i < us.len() {
        if may_hold(envs, &us[i], p) {
            return true;
        }
        i += 1;
    }
    false
}

/// `us.filter fun a => envs.any (·.reqty.action == a)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn live_acts(envs: &Vec<Env>, us: &Vec<Uid>) -> Vec<Uid> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= us.len(),
        decreases us.len() - i
    ))]
    while i < us.len() {
        if has_action(envs, &us[i]) {
            out.push(clone_uid(&us[i]));
        }
        i += 1;
    }
    out
}

/// `us.any (actionHolds shared · p.actionScope)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn any_holds(shared: &Vec<ActsEntry>, us: &Vec<Uid>, p: &Policy) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= us.len(),
        decreases us.len() - i
    ))]
    while i < us.len() {
        if action_holds(shared, &us[i], &p.action_scope) {
            return true;
        }
        i += 1;
    }
    false
}

/// `items.filter fun it => us.any (actionHolds shared · it.2.1.actionScope)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn live_in_acts(shared: &Vec<ActsEntry>, us: &Vec<Uid>, items: &Vec<Item>) -> Vec<Item> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= items.len(),
        decreases items.len() - i
    ))]
    while i < items.len() {
        if any_holds(shared, us, &items[i].policy) {
            out.push(clone_item(&items[i]));
        }
        i += 1;
    }
    out
}

/// `liveIn` (`FullPath.lean:87`), with `sa` as in the module comment.
pub fn live_in(
    envs: &Vec<Env>,
    sa: Option<&Vec<ActsEntry>>,
    us: &Vec<Uid>,
    items: &Vec<Item>,
) -> Vec<Item> {
    match sa {
        None => live_in_envs(envs, us, items),
        Some(shared) => live_in_acts(shared, &live_acts(envs, us), items),
    }
}

/// `liveIn` (`FullPath.lean:87`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn live_in_envs(envs: &Vec<Env>, us: &Vec<Uid>, items: &Vec<Item>) -> Vec<Item> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= items.len(),
        decreases items.len() - i
    ))]
    while i < items.len() {
        if any_may_hold(envs, us, &items[i].policy) {
            out.push(clone_item(&items[i]));
        }
        i += 1;
    }
    out
}

/// `liveRefine` (`FullPath.lean:112`).
pub fn live_refine(_keep: &Vec<bool>, genvs: &Vec<Env>, it: &Item) -> Option<Item> {
    if live_for(genvs, it) {
        Some(clone_item(it))
    } else {
        None
    }
}

/// The `base`, `refine` and `pays` of `splitFull` (`FullPath.lean:118`).
pub struct FullSplit;

impl Split for FullSplit {
    fn base(&self, envs: &Vec<Env>, l: &Vec<Item>) -> Result<Tree, CompileErr> {
        index_tree(envs, &pin_vars(), 0, l)
    }
    fn refine(
        &self,
        keep: &Vec<bool>,
        genvs: &Vec<Env>,
        it: &Item,
    ) -> Result<Option<Item>, CompileErr> {
        Ok(live_refine(keep, genvs, it))
    }
    fn pays(&self, l: &Vec<Item>, grp: &Vec<Group>) -> Result<bool, CompileErr> {
        pays_full(l, grp)
    }
}

/// `classTree` (`FullPath.lean:123`).
pub fn class_tree(envs: &Vec<Env>, us: &Vec<Uid>, items: &Vec<Item>) -> Result<Tree, CompileErr> {
    class_tree_sa(envs, None, us, items)
}

/// `classTree`, with `sa` as in the module comment.
pub fn class_tree_sa(
    envs: &Vec<Env>,
    sa: Option<&Vec<ActsEntry>>,
    us: &Vec<Uid>,
    items: &Vec<Item>,
) -> Result<Tree, CompileErr> {
    split_tree(
        &FullSplit,
        &split_vars(),
        0,
        &envs_of(envs, us),
        &live_in(envs, sa, us, items),
    )
}

/// `cs.map fun us => (us, classTree envs us items)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn class_trees(
    envs: &Vec<Env>,
    sa: Option<&Vec<ActsEntry>>,
    cs: &Vec<Vec<Uid>>,
    items: &Vec<Item>,
) -> Result<Vec<(Vec<Uid>, Tree)>, CompileErr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= cs.len(),
        decreases cs.len() - i
    ))]
    while i < cs.len() {
        match class_tree_sa(envs, sa, &cs[i], items) {
            Ok(t) => out.push((clone_uids(&cs[i]), t)),
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(out)
}

/// `dispatchTree` (`FullPath.lean:128`).
pub fn dispatch_tree(envs: &Vec<Env>, items: &Vec<Item>) -> Result<Tree, CompileErr> {
    dispatch_tree_sa(envs, None, items)
}

/// `dispatchTree`, with `sa` as in the module comment.
pub fn dispatch_tree_sa(
    envs: &Vec<Env>,
    sa: Option<&Vec<ActsEntry>>,
    items: &Vec<Item>,
) -> Result<Tree, CompileErr> {
    let cs = action_classes_sa(envs, sa, items);
    if cs.len() == 0 {
        Ok(Tree::Leaf(clone_envs(envs), clone_items(items)))
    } else {
        match class_trees(envs, sa, &cs, items) {
            Ok(ts) => Ok(Tree::Action(ts)),
            Err(e) => Err(e),
        }
    }
}

/// `items.filter (anyAction ·.2.1 == b)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn with_any_action(b: bool, items: &Vec<Item>) -> Vec<Item> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= items.len(),
        decreases items.len() - i
    ))]
    while i < items.len() {
        if any_action(&items[i].policy) == b {
            out.push(clone_item(&items[i]));
        }
        i += 1;
    }
    out
}

/// `fullTree` (`FullPath.lean:136`).
pub fn full_tree(envs: &Vec<Env>, mode: &Mode, items: &Vec<Item>) -> Result<Tree, CompileErr> {
    full_tree_sa(envs, None, mode, items)
}

/// `fullTree`, with `sa` as in the module comment.
pub fn full_tree_sa(
    envs: &Vec<Env>,
    sa: Option<&Vec<ActsEntry>>,
    mode: &Mode,
    items: &Vec<Item>,
) -> Result<Tree, CompileErr> {
    match mode {
        Mode::Plain => Ok(Tree::Leaf(clone_envs(envs), clone_items(items))),
        Mode::Dispatch => match dispatch_tree_sa(envs, sa, &with_any_action(false, items)) {
            Ok(d) => match index_tree(envs, &pin_vars(), 0, &with_any_action(true, items)) {
                Ok(x) => Ok(Tree::Seq(Box::new(d), Box::new(x))),
                Err(e) => Err(e),
            },
            Err(e) => Err(e),
        },
    }
}

/// The `blk` and `blkIn` of `arrange` in `codeOf`: `fullBlock` and `classBlock envs`.
pub struct FullLower {
    pub envs: Vec<Env>,
}

impl Lower for FullLower {
    fn code_in(&self, us: &Vec<Uid>, it: &Item) -> Result<Code, CompileErr> {
        Ok(class_block(&self.envs, us, it))
    }
    fn code(&self, it: &Item) -> Result<Code, CompileErr> {
        Ok(full_block(it))
    }
}

/// `arrange envs mode fullBlock (classBlock envs)` (`FullPath.lean:147`).
pub fn arrange(envs: &Vec<Env>, mode: &Mode, items: &Vec<Item>) -> Result<Code, CompileErr> {
    arrange_sa(envs, None, mode, items)
}

/// `arrange`, with `sa` as in the module comment.
pub fn arrange_sa(
    envs: &Vec<Env>,
    sa: Option<&Vec<ActsEntry>>,
    mode: &Mode,
    items: &Vec<Item>,
) -> Result<Code, CompileErr> {
    match full_tree_sa(envs, sa, mode, items) {
        Ok(t) => lower_tree(
            &FullLower {
                envs: clone_envs(envs),
            },
            None,
            &schedule(t),
        ),
        Err(e) => Err(e),
    }
}

/// `falseEverywhere` (`FullPath.lean:156`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn false_everywhere(it: &Item) -> bool {
    let xs: &Vec<Ann> = anns(&it.typing);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        if !ann_is(false, &xs[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// `items.filter (!falseEverywhere ·)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn not_false_everywhere(items: &Vec<Item>) -> Vec<Item> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= items.len(),
        decreases items.len() - i
    ))]
    while i < items.len() {
        if !false_everywhere(&items[i]) {
            out.push(clone_item(&items[i]));
        }
        i += 1;
    }
    out
}

/// `codeOf` (`FullPath.lean:160`).
pub fn code_of(
    envs: &Vec<Env>,
    mode: &Mode,
    ps: Vec<(Policy, MTypedExpr)>,
) -> Result<Code, CompileErr> {
    code_of_sa(envs, None, mode, ps)
}

/// `codeOf`, with `sa` as in the module comment.
pub fn code_of_sa(
    envs: &Vec<Env>,
    sa: Option<&Vec<ActsEntry>>,
    mode: &Mode,
    ps: Vec<(Policy, MTypedExpr)>,
) -> Result<Code, CompileErr> {
    match index(0, ps) {
        Ok(items) => match arrange_sa(envs, sa, mode, &not_false_everywhere(&items)) {
            Ok(c) => Ok(Code::Seq(Box::new(c), Box::new(Code::Halt))),
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    }
}
