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

//! `CedarcSpec/Exec/Tree.lean` (54-172): the items of a policy set, the dispatch tree, its
//! lowering to code, the items of its leaves, and the trees `indexTree` and `splitTree` build.
//!
//! The Lean is generic in the item type `α`, and `cedarc` only builds trees of `Item`, so the
//! Rust `Tree` holds `Item`s. `indexTree` is always applied to `(·.2.1)` and is ported at that
//! instance. The function arguments of `lowerTree` (`codeIn`, `code`) and of `splitTree`
//! (`base`, `refine`, `pays`) are the traits `Lower` and `Split`, which the full and the
//! decision program implement; their methods return `Result` so that an instance can return
//! `Overflow`. The code of the items in `lowerTree` is `code` outside any class and `codeIn us`
//! under the class `us` (`cls`).

use crate::clone::*;
use crate::eq::*;
use crate::err::CompileErr;
use crate::ir::Code;
use crate::irhelp::*;
use crate::types::*;
use alloc::boxed::Box;
use alloc::rc::Rc;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `Item` (`Tree.lean:70`): a policy with its position and its merged typing.
pub struct Item {
    pub pos: usize,
    pub policy: Rc<Policy>,
    pub typing: Rc<MTypedExpr>,
}

/// A copy of an `Item`.
pub fn clone_item(it: &Item) -> Item {
    Item {
        pos: it.pos,
        policy: Rc::clone(&it.policy),
        typing: Rc::clone(&it.typing),
    }
}

/// A copy of a list of items.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn clone_items(xs: &Vec<Item>) -> Vec<Item> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        out.push(clone_item(&xs[i]));
        i += 1;
    }
    out
}

/// A policy and typing that stand in for one moved out of a vector.
fn dummy_pm() -> (Policy, MTypedExpr) {
    (
        Policy {
            id: Vec::new(),
            effect: Effect::Permit,
            principal_scope: Scope::Any,
            action_scope: ActionScope::ActionScope(Scope::Any),
            resource_scope: Scope::Any,
            condition: Vec::new(),
        },
        MTypedExpr::Lit(Prim::Bool(false), Vec::new()),
    )
}

/// `ps[i]`, replaced in `ps` by a dummy.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i < old(ps).len(),
    ensures final(ps).len() == old(ps).len()
))]
fn take_pm(ps: &mut Vec<(Policy, MTypedExpr)>, i: usize) -> (Policy, MTypedExpr) {
    let mut d = dummy_pm();
    core::mem::swap(&mut ps[i], &mut d);
    d
}

/// `index` (`Tree.lean:73`). Takes `ps` by value and moves each policy and typing into its
/// `Item`. `Overflow` if the last position does not fit in a `usize`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn index(k: usize, mut ps: Vec<(Policy, MTypedExpr)>) -> Result<Vec<Item>, CompileErr> {
    if ps.len() > 0 && ps.len() - 1 > usize::MAX - k {
        return Err(CompileErr::Overflow);
    }
    let mut out = Vec::new();
    let mut i = 0;
    proof_decl! { let ghost n = ps.len(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ps.len(), ps.len() == n, ps.len() == 0 || k + (ps.len() - 1) <= usize::MAX,
        decreases ps.len() - i
    ))]
    while i < ps.len() {
        let (p, m) = take_pm(&mut ps, i);
        out.push(Item {
            pos: k + i,
            policy: Rc::new(p),
            typing: Rc::new(m),
        });
        i += 1;
    }
    Ok(out)
}

/// `Tree Item` (`Tree.lean:78`).
pub enum Tree {
    Leaf(Vec<Env>, Vec<Item>),
    Action(Vec<(Vec<Uid>, Tree)>),
    TypeIs(Var, Vec<(Name, Tree)>),
    Uid(Var, Vec<(Uid, Tree)>, Box<Tree>),
    Seq(Box<Tree>, Box<Tree>),
    Halt,
}

/// The `codeIn` and `code` of `lowerTree`.
pub trait Lower {
    fn code_in(&self, us: &Vec<Uid>, it: &Item) -> Result<Code, CompileErr>;
    fn code(&self, it: &Item) -> Result<Code, CompileErr>;
}

/// The code of an item: `codeIn us` under the class `us`, `code` outside any class.
pub fn item_code<L: Lower>(l: &L, cls: Option<&Vec<Uid>>, it: &Item) -> Result<Code, CompileErr> {
    match cls {
        Some(us) => l.code_in(us, it),
        None => l.code(it),
    }
}

/// `items.map code`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn lower_items<L: Lower>(
    l: &L,
    cls: Option<&Vec<Uid>>,
    items: &Vec<Item>,
) -> Result<Vec<Code>, CompileErr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= items.len(),
        decreases items.len() - i
    ))]
    while i < items.len() {
        match item_code(l, cls, &items[i]) {
            Ok(c) => out.push(c),
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(out)
}

/// `lowerTree` (`Tree.lean:97`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases t))]
pub fn lower_tree<L: Lower>(l: &L, cls: Option<&Vec<Uid>>, t: &Tree) -> Result<Code, CompileErr> {
    match t {
        Tree::Leaf(_, items) => match lower_items(l, cls, items) {
            Ok(cs) => Ok(seqs(cs)),
            Err(e) => Err(e),
        },
        Tree::Action(cs) => match lower_classes(l, cs) {
            Ok(x) => Ok(dispatch_in(&x)),
            Err(e) => Err(e),
        },
        Tree::TypeIs(v, cs) => match lower_cases(l, cls, cs) {
            Ok(x) => Ok(type_chain(v, &x)),
            Err(e) => Err(e),
        },
        Tree::Uid(v, gs, rest) => match lower_tree(l, cls, rest) {
            Ok(r) => match lower_groups(l, cls, gs) {
                Ok(x) => Ok(Code::Seq(Box::new(r), Box::new(uid_chain(v, &x)))),
                Err(e) => Err(e),
            },
            Err(e) => Err(e),
        },
        Tree::Seq(a, b) => match lower_tree(l, cls, a) {
            Ok(ca) => match lower_tree(l, cls, b) {
                Ok(cb) => Ok(Code::Seq(Box::new(ca), Box::new(cb))),
                Err(e) => Err(e),
            },
            Err(e) => Err(e),
        },
        Tree::Halt => Ok(Code::Halt),
    }
}

/// `lowerClasses` (`Tree.lean:106`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases cs))]
pub fn lower_classes<L: Lower>(
    l: &L,
    cs: &Vec<(Vec<Uid>, Tree)>,
) -> Result<Vec<(Vec<Uid>, Code)>, CompileErr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= cs.len(),
        decreases cs.len() - i
    ))]
    while i < cs.len() {
        proof! { assert(decreases_to!(cs => cs[i as int].1)); }
        match lower_tree(l, Some(&cs[i].0), &cs[i].1) {
            Ok(c) => out.push((clone_uids(&cs[i].0), c)),
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(out)
}

/// `lowerCases` (`Tree.lean:112`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases cs))]
pub fn lower_cases<L: Lower>(
    l: &L,
    cls: Option<&Vec<Uid>>,
    cs: &Vec<(Name, Tree)>,
) -> Result<Vec<(Name, Code)>, CompileErr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= cs.len(),
        decreases cs.len() - i
    ))]
    while i < cs.len() {
        proof! { assert(decreases_to!(cs => cs[i as int].1)); }
        match lower_tree(l, cls, &cs[i].1) {
            Ok(c) => out.push((clone_name(&cs[i].0), c)),
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(out)
}

/// `lowerGroups` (`Tree.lean:118`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases gs))]
pub fn lower_groups<L: Lower>(
    l: &L,
    cls: Option<&Vec<Uid>>,
    gs: &Vec<(Uid, Tree)>,
) -> Result<Vec<(Uid, Code)>, CompileErr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= gs.len(),
        decreases gs.len() - i
    ))]
    while i < gs.len() {
        proof! { assert(decreases_to!(gs => gs[i as int].1)); }
        match lower_tree(l, cls, &gs[i].1) {
            Ok(c) => out.push((clone_uid(&gs[i].0), c)),
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(out)
}

/// `acc ++ leafItems t` (`Tree.lean:126`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases t))]
pub fn leaf_items_into(t: &Tree, acc: Vec<Vec<Item>>) -> Vec<Vec<Item>> {
    match t {
        Tree::Leaf(_, items) => {
            let mut acc = acc;
            acc.push(clone_items(items));
            acc
        }
        Tree::Action(cs) => leaf_items_classes(cs, acc),
        Tree::TypeIs(_, cs) => leaf_items_cases(cs, acc),
        Tree::Uid(_, gs, rest) => leaf_items_groups(gs, leaf_items_into(rest, acc)),
        Tree::Seq(a, b) => leaf_items_into(b, leaf_items_into(a, acc)),
        Tree::Halt => acc,
    }
}

/// `acc ++ leafItemsClasses cs` (`Tree.lean:135`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases cs))]
pub fn leaf_items_classes(cs: &Vec<(Vec<Uid>, Tree)>, acc: Vec<Vec<Item>>) -> Vec<Vec<Item>> {
    let mut acc = acc;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= cs.len(),
        decreases cs.len() - i
    ))]
    while i < cs.len() {
        proof! { assert(decreases_to!(cs => cs[i as int].1)); }
        acc = leaf_items_into(&cs[i].1, acc);
        i += 1;
    }
    acc
}

/// `acc ++ leafItemsCases cs` (`Tree.lean:140`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases cs))]
pub fn leaf_items_cases(cs: &Vec<(Name, Tree)>, acc: Vec<Vec<Item>>) -> Vec<Vec<Item>> {
    let mut acc = acc;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= cs.len(),
        decreases cs.len() - i
    ))]
    while i < cs.len() {
        proof! { assert(decreases_to!(cs => cs[i as int].1)); }
        acc = leaf_items_into(&cs[i].1, acc);
        i += 1;
    }
    acc
}

/// `acc ++ leafItemsGroups gs` (`Tree.lean:145`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases gs))]
pub fn leaf_items_groups(gs: &Vec<(Uid, Tree)>, acc: Vec<Vec<Item>>) -> Vec<Vec<Item>> {
    let mut acc = acc;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= gs.len(),
        decreases gs.len() - i
    ))]
    while i < gs.len() {
        proof! { assert(decreases_to!(gs => gs[i as int].1)); }
        acc = leaf_items_into(&gs[i].1, acc);
        i += 1;
    }
    acc
}

/// `leafItems` (`Tree.lean:126`).
pub fn leaf_items(t: &Tree) -> Vec<Vec<Item>> {
    leaf_items_into(t, Vec::new())
}

/// `t` is a leaf with no item.
pub fn is_empty_leaf(t: &Tree) -> bool {
    match t {
        Tree::Leaf(_, items) => items.len() == 0,
        _ => false,
    }
}

/// `dropEmpty` (`Tree.lean`, the level 2 pass): the tree with the empty leaves next to other trees
/// dropped, in every `seq`, children first (`dropEmptyLeaf`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases t))]
pub fn drop_empty(t: &Tree) -> Tree {
    match t {
        Tree::Leaf(envs, items) => Tree::Leaf(clone_envs(envs), clone_items(items)),
        Tree::Action(cs) => Tree::Action(drop_empty_classes(cs)),
        Tree::TypeIs(v, cs) => Tree::TypeIs(clone_var(v), drop_empty_cases(cs)),
        Tree::Uid(v, gs, rest) => Tree::Uid(
            clone_var(v),
            drop_empty_groups(gs),
            Box::new(drop_empty(rest)),
        ),
        Tree::Seq(a, b) => {
            let ra = drop_empty(a);
            let rb = drop_empty(b);
            if is_empty_leaf(&ra) {
                rb
            } else if is_empty_leaf(&rb) {
                ra
            } else {
                Tree::Seq(Box::new(ra), Box::new(rb))
            }
        }
        Tree::Halt => Tree::Halt,
    }
}

/// `dropEmptyClasses`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases cs))]
pub fn drop_empty_classes(cs: &Vec<(Vec<Uid>, Tree)>) -> Vec<(Vec<Uid>, Tree)> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= cs.len(),
        decreases cs.len() - i
    ))]
    while i < cs.len() {
        proof! { assert(decreases_to!(cs => cs[i as int].1)); }
        out.push((clone_uids(&cs[i].0), drop_empty(&cs[i].1)));
        i += 1;
    }
    out
}

/// `dropEmptyCases`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases cs))]
pub fn drop_empty_cases(cs: &Vec<(Name, Tree)>) -> Vec<(Name, Tree)> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= cs.len(),
        decreases cs.len() - i
    ))]
    while i < cs.len() {
        proof! { assert(decreases_to!(cs => cs[i as int].1)); }
        out.push((clone_name(&cs[i].0), drop_empty(&cs[i].1)));
        i += 1;
    }
    out
}

/// `dropEmptyGroups`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases gs))]
pub fn drop_empty_groups(gs: &Vec<(Uid, Tree)>) -> Vec<(Uid, Tree)> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= gs.len(),
        decreases gs.len() - i
    ))]
    while i < gs.len() {
        proof! { assert(decreases_to!(gs => gs[i as int].1)); }
        out.push((clone_uid(&gs[i].0), drop_empty(&gs[i].1)));
        i += 1;
    }
    out
}

/// `phaseTree (·.2.1)` (`Tree.lean`): `index_tree`, then the level 2 sequence (`drop_empty`).
pub fn phase_tree(envs: &Vec<Env>, vs: &Vec<Var>, l: &Vec<Item>) -> Result<Tree, CompileErr> {
    match index_tree(envs, vs, 0, l) {
        Ok(t) => Ok(drop_empty(&t)),
        Err(e) => Err(e),
    }
}

/// The key equality and the copies `pinnedGroups` needs on items pinned to a UID.
pub struct ItemClass;

impl Class<Uid, Item> for ItemClass {
    fn key_eq(&self, a: &Uid, b: &Uid) -> bool {
        uid_eq(a, b)
    }
    fn dup_key(&self, k: &Uid) -> Uid {
        clone_uid(k)
    }
    fn dup(&self, x: &Item) -> Item {
        clone_item(x)
    }
}

/// `L.map fun it => pinOf v it.2.1`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn pins(v: &Var, l: &Vec<Item>) -> Vec<Option<Uid>> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= l.len(),
        decreases l.len() - i
    ))]
    while i < l.len() {
        out.push(pin_of(v, &l[i].policy));
        i += 1;
    }
    out
}

/// `L.filter fun it => (pinOf v it.2.1).isNone`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn unpinned(v: &Var, l: &Vec<Item>) -> Vec<Item> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= l.len(),
        decreases l.len() - i
    ))]
    while i < l.len() {
        if is_none_uid(&pin_of(v, &l[i].policy)) {
            out.push(clone_item(&l[i]));
        }
        i += 1;
    }
    out
}

/// `Option.isNone`.
pub fn is_none_uid(u: &Option<Uid>) -> bool {
    match u {
        Some(_) => false,
        None => true,
    }
}

/// `gs.map fun g => (g.1, .leaf envs g.2)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn pinned_leaves(envs: &Vec<Env>, gs: &Vec<(Uid, Vec<Item>)>) -> Vec<(Uid, Tree)> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= gs.len(),
        decreases gs.len() - i
    ))]
    while i < gs.len() {
        out.push((
            clone_uid(&gs[i].0),
            Tree::Leaf(clone_envs(envs), clone_items(&gs[i].1)),
        ));
        i += 1;
    }
    out
}

/// `indexTree (·.2.1) envs (vs.drop i) L` (`Tree.lean:162`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    decreases vs.len() - i
))]
pub fn index_tree(
    envs: &Vec<Env>,
    vs: &Vec<Var>,
    i: usize,
    l: &Vec<Item>,
) -> Result<Tree, CompileErr> {
    if i >= vs.len() {
        return Ok(Tree::Leaf(clone_envs(envs), clone_items(l)));
    }
    let v = &vs[i];
    let keys = pins(v, l);
    let gs = pinned_groups(&ItemClass, &keys, l);
    match pays_pinned(&gs) {
        Ok(true) => match index_tree(envs, vs, i + 1, &unpinned(v, l)) {
            Ok(rest) => Ok(Tree::Uid(
                clone_var(v),
                pinned_leaves(envs, &gs),
                Box::new(rest),
            )),
            Err(e) => Err(e),
        },
        Ok(false) => index_tree(envs, vs, i + 1, l),
        Err(e) => Err(e),
    }
}

/// A group of `splitTree`: a type of the variable with its environments, and what `refine`
/// makes of each item of the branch there.
pub type Group = ((Name, Vec<Env>), Vec<Option<Item>>);

/// The `base`, `refine` and `pays` of `splitTree`.
pub trait Split {
    fn base(&self, envs: &Vec<Env>, l: &Vec<Item>) -> Result<Tree, CompileErr>;
    fn refine(
        &self,
        keep: &Vec<bool>,
        genvs: &Vec<Env>,
        it: &Item,
    ) -> Result<Option<Item>, CompileErr>;
    fn pays(&self, l: &Vec<Item>, grp: &Vec<Group>) -> Result<bool, CompileErr>;
}

/// `envs.map (varType v · == t)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn keep_of_type(v: &Var, envs: &Vec<Env>, t: &Name) -> Vec<bool> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= envs.len(),
        decreases envs.len() - i
    ))]
    while i < envs.len() {
        out.push(name_eq(&var_type(v, &envs[i]), t));
        i += 1;
    }
    out
}

/// `L.map (refine keep genvs)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn refine_all<S: Split>(
    s: &S,
    keep: &Vec<bool>,
    genvs: &Vec<Env>,
    l: &Vec<Item>,
) -> Result<Vec<Option<Item>>, CompileErr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= l.len(),
        decreases l.len() - i
    ))]
    while i < l.len() {
        match s.refine(keep, genvs, &l[i]) {
            Ok(r) => out.push(r),
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(out)
}

/// `gs.map fun g => (g, L.map (refine (envs.map (varType v · == g.1)) g.2))`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn split_groups<S: Split>(
    s: &S,
    v: &Var,
    envs: &Vec<Env>,
    gs: &Vec<(Name, Vec<Env>)>,
    l: &Vec<Item>,
) -> Result<Vec<Group>, CompileErr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= gs.len(),
        decreases gs.len() - i
    ))]
    while i < gs.len() {
        let keep = keep_of_type(v, envs, &gs[i].0);
        match refine_all(s, &keep, &gs[i].1, l) {
            Ok(r) => out.push(((clone_name(&gs[i].0), clone_envs(&gs[i].1)), r)),
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(out)
}

/// `xs.filterMap id`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn somes(xs: &Vec<Option<Item>>) -> Vec<Item> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        match &xs[i] {
            Some(it) => out.push(clone_item(it)),
            None => {}
        }
        i += 1;
    }
    out
}

/// `grp.map fun x => (x.1.1, splitTree base refine pays (vs.drop i) x.1.2 (x.2.filterMap id))`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i <= vs.len(),
    decreases vs.len() - i, 1nat
))]
pub fn split_cases<S: Split>(
    s: &S,
    vs: &Vec<Var>,
    i: usize,
    grp: &Vec<Group>,
) -> Result<Vec<(Name, Tree)>, CompileErr> {
    let mut out = Vec::new();
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= grp.len(), i <= vs.len(),
        decreases grp.len() - j
    ))]
    while j < grp.len() {
        match split_tree(s, vs, i, &(grp[j].0).1, &somes(&grp[j].1)) {
            Ok(t) => out.push((clone_name(&(grp[j].0).0), t)),
            Err(e) => return Err(e),
        }
        j += 1;
    }
    Ok(out)
}

/// `splitTree base refine pays (vs.drop i) envs L` (`Tree.lean:177`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i <= vs.len(),
    decreases vs.len() - i, 0nat
))]
pub fn split_tree<S: Split>(
    s: &S,
    vs: &Vec<Var>,
    i: usize,
    envs: &Vec<Env>,
    l: &Vec<Item>,
) -> Result<Tree, CompileErr> {
    if i >= vs.len() {
        return s.base(envs, l);
    }
    let v = &vs[i];
    let gs = groups_of(v, envs);
    if gs.len() <= 1 {
        return split_tree(s, vs, i + 1, envs, l);
    }
    match split_groups(s, v, envs, &gs, l) {
        Ok(grp) => match s.pays(l, &grp) {
            Ok(true) => match split_cases(s, vs, i + 1, &grp) {
                Ok(cs) => Ok(Tree::TypeIs(clone_var(v), cs)),
                Err(e) => Err(e),
            },
            Ok(false) => split_tree(s, vs, i + 1, envs, l),
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    }
}
