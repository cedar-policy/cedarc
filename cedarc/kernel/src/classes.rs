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

//! The classes of environments (`spec/CedarcSpec/Exec/MergedTyping.lean`, section "Classes of
//! environments"): `VarSet`, `varsOf`, `canonTab`, `groupFirstFit`. The kernel adds `VTree`
//! (one `varsOf` per node, built once per policy) and `EnvIds` (the fields of the request types,
//! interned to numbers), which the Lean spec does not need. A lookup out of range gives the
//! default of Lean's `getD`.

use crate::eq::*;
use crate::types::*;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `VarSet` (`MergedTyping.lean:561`).
pub struct VarSet {
    pub principal: bool,
    pub action: bool,
    pub resource: bool,
    pub context: bool,
}

/// `VarSet.empty`.
pub fn vs_empty() -> VarSet {
    VarSet {
        principal: false,
        action: false,
        resource: false,
        context: false,
    }
}

/// `VarSet.union`.
pub fn vs_union(a: &VarSet, b: &VarSet) -> VarSet {
    VarSet {
        principal: a.principal || b.principal,
        action: a.action || b.action,
        resource: a.resource || b.resource,
        context: a.context || b.context,
    }
}

/// `VarSet.code`: the position of `v` in `canonTab`, at most 15.
pub fn vs_code(v: &VarSet) -> usize {
    let lo = if v.principal {
        if v.action { 3 } else { 1 }
    } else if v.action {
        2
    } else {
        0
    };
    let hi = if v.resource {
        if v.context { 12 } else { 4 }
    } else if v.context {
        8
    } else {
        0
    };
    lo + hi
}

/// `VarSet.ofCode`.
pub fn vs_of_code(c: usize) -> VarSet {
    VarSet {
        principal: c % 2 == 1,
        action: c / 2 % 2 == 1,
        resource: c / 4 % 2 == 1,
        context: c / 8 % 2 == 1,
    }
}

/// `varsOf` of a variable.
pub fn vs_of_var(v: &Var) -> VarSet {
    match v {
        Var::Principal => VarSet {
            principal: true,
            action: false,
            resource: false,
            context: false,
        },
        Var::Action => VarSet {
            principal: false,
            action: true,
            resource: false,
            context: false,
        },
        Var::Resource => VarSet {
            principal: false,
            action: false,
            resource: true,
            context: false,
        },
        Var::Context => VarSet {
            principal: false,
            action: false,
            resource: false,
            context: true,
        },
    }
}

/// `varsOf` (`MergedTyping.lean:589`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases x))]
pub fn vars_of(x: &Expr) -> VarSet {
    match x {
        Expr::Lit(_) => vs_empty(),
        Expr::Var(v) => vs_of_var(v),
        Expr::Ite(a, b, c) => vs_union(&vs_union(&vars_of(a), &vars_of(b)), &vars_of(c)),
        Expr::And(a, b) => vs_union(&vars_of(a), &vars_of(b)),
        Expr::Or(a, b) => vs_union(&vars_of(a), &vars_of(b)),
        Expr::BinaryApp(_, a, b) => vs_union(&vars_of(a), &vars_of(b)),
        Expr::UnaryApp(_, a) => vars_of(a),
        Expr::HasAttr(a, _) => vars_of(a),
        Expr::ExtHasAttr(a, _, _) => vars_of(a),
        Expr::GetAttr(a, _) => vars_of(a),
        Expr::Set(xs) => vars_of_list(xs),
        Expr::Call(_, xs) => vars_of_list(xs),
        Expr::Record(axs) => vars_of_rec(axs),
    }
}

/// `varsOfList`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases xs))]
pub fn vars_of_list(xs: &Vec<Expr>) -> VarSet {
    let mut vs = vs_empty();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        proof! { assert(decreases_to!(xs => xs[i as int])); }
        vs = vs_union(&vs, &vars_of(&xs[i]));
        i += 1;
    }
    vs
}

/// `varsOfRec`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases axs))]
pub fn vars_of_rec(axs: &Vec<(Vec<u8>, Expr)>) -> VarSet {
    let mut vs = vs_empty();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= axs.len(),
        decreases axs.len() - i
    ))]
    while i < axs.len() {
        proof! { assert(decreases_to!(axs => axs[i as int])); }
        vs = vs_union(&vs, &vars_of(&axs[i].1));
        i += 1;
    }
    vs
}

/// `varsOf` at every node of an expression: `vs` is `varsOf` of the node, `kids` the trees of
/// the children (the operands in order, the elements of a set or call, the values of a record).
pub struct VTree {
    pub vs: VarSet,
    pub kids: Vec<VTree>,
}

/// The union of the `vs` of `kids`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn vs_of_kids(kids: &Vec<VTree>) -> VarSet {
    let mut vs = vs_empty();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= kids.len(),
        decreases kids.len() - i
    ))]
    while i < kids.len() {
        vs = vs_union(&vs, &kids[i].vs);
        i += 1;
    }
    vs
}

/// A node whose set is the union of the sets of `kids`.
pub fn vt_node(kids: Vec<VTree>) -> VTree {
    let vs = vs_of_kids(&kids);
    VTree { vs, kids }
}

pub fn vt_leaf(vs: VarSet) -> VTree {
    VTree {
        vs,
        kids: Vec::new(),
    }
}

pub fn vt_one(a: VTree) -> VTree {
    let mut kids = Vec::with_capacity(1);
    kids.push(a);
    vt_node(kids)
}

pub fn vt_two(a: VTree, b: VTree) -> VTree {
    let mut kids = Vec::with_capacity(2);
    kids.push(a);
    kids.push(b);
    vt_node(kids)
}

pub fn vt_three(a: VTree, b: VTree, c: VTree) -> VTree {
    let mut kids = Vec::with_capacity(3);
    kids.push(a);
    kids.push(b);
    kids.push(c);
    vt_node(kids)
}

/// `vts[k]`, or `leaf` out of range.
pub fn vt_at<'a>(vts: &'a Vec<VTree>, k: usize, leaf: &'a VTree) -> &'a VTree {
    if k < vts.len() { &vts[k] } else { leaf }
}

/// The tree of child `k` of the node `vt`.
pub fn vt_kid<'a>(vt: &'a VTree, k: usize, leaf: &'a VTree) -> &'a VTree {
    vt_at(&vt.kids, k, leaf)
}

/// The tree of `x`, in one pass.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases x))]
pub fn vtree_of(x: &Expr) -> VTree {
    match x {
        Expr::Lit(_) => vt_leaf(vs_empty()),
        Expr::Var(v) => vt_leaf(vs_of_var(v)),
        Expr::Ite(a, b, c) => vt_three(vtree_of(a), vtree_of(b), vtree_of(c)),
        Expr::And(a, b) => vt_two(vtree_of(a), vtree_of(b)),
        Expr::Or(a, b) => vt_two(vtree_of(a), vtree_of(b)),
        Expr::BinaryApp(_, a, b) => vt_two(vtree_of(a), vtree_of(b)),
        Expr::UnaryApp(_, a) => vt_one(vtree_of(a)),
        Expr::HasAttr(a, _) => vt_one(vtree_of(a)),
        Expr::ExtHasAttr(a, _, _) => vt_one(vtree_of(a)),
        Expr::GetAttr(a, _) => vt_one(vtree_of(a)),
        Expr::Set(xs) => vt_node(vtrees_of(xs)),
        Expr::Call(_, xs) => vt_node(vtrees_of(xs)),
        Expr::Record(axs) => vt_node(vtrees_of_rec(axs)),
    }
}

/// The trees of the elements of `xs`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases xs))]
pub fn vtrees_of(xs: &Vec<Expr>) -> Vec<VTree> {
    let mut out = Vec::with_capacity(xs.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(), out.len() == i,
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        proof! { assert(decreases_to!(xs => xs[i as int])); }
        out.push(vtree_of(&xs[i]));
        i += 1;
    }
    out
}

/// The trees of the field values of `axs`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases axs))]
pub fn vtrees_of_rec(axs: &Vec<(Vec<u8>, Expr)>) -> Vec<VTree> {
    let mut out = Vec::with_capacity(axs.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= axs.len(), out.len() == i,
        decreases axs.len() - i
    ))]
    while i < axs.len() {
        proof! { assert(decreases_to!(axs => axs[i as int])); }
        out.push(vtree_of(&axs[i].1));
        i += 1;
    }
    out
}

/// The fields of the request types of the environments, as numbers: two environments have
/// the same number in a field iff the field values are equal.
pub struct EnvIds {
    pub principal: Vec<usize>,
    pub action: Vec<usize>,
    pub resource: Vec<usize>,
    pub context: Vec<usize>,
}

/// `v[i]`, or 0 out of range (`List.getD`).
pub fn get0(v: &Vec<usize>, i: usize) -> usize {
    if i < v.len() { v[i] } else { 0 }
}

/// The field `which` of the request types of environments `i` and `r` are equal: 0 is the
/// principal, 1 the action, 2 the resource, anything else the context.
#[cfg_attr(verus_keep_ghost, verus_spec(b => requires i < envs.len(), r < envs.len()))]
pub fn field_eq(envs: &Vec<Env>, which: usize, i: usize, r: usize) -> bool {
    if which == 0 {
        name_eq(&envs[i].reqty.principal, &envs[r].reqty.principal)
    } else if which == 1 {
        uid_eq(&envs[i].reqty.action, &envs[r].reqty.action)
    } else if which == 2 {
        name_eq(&envs[i].reqty.resource, &envs[r].reqty.resource)
    } else {
        fields_eq(&envs[i].reqty.context, &envs[r].reqty.context)
    }
}

/// The number of field `which` of environment `i`: the position in `reps` (the first
/// environments of the distinct values so far) of an equal one, else a new entry.
#[cfg_attr(verus_keep_ghost, verus_spec(r => requires i < envs.len()))]
pub fn intern(envs: &Vec<Env>, which: usize, i: usize, reps: &mut Vec<usize>) -> usize {
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= reps.len(), reps.len() == old(reps).len(), i < envs.len(),
        decreases reps.len() - j
    ))]
    while j < reps.len() {
        let r = reps[j];
        if r < envs.len() && field_eq(envs, which, i, r) {
            return j;
        }
        j += 1;
    }
    reps.push(i);
    reps.len() - 1
}

/// The numbers of the four fields of every environment.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.principal.len() == envs.len(), r.action.len() == envs.len(),
        r.resource.len() == envs.len(), r.context.len() == envs.len()
))]
pub fn env_ids(envs: &Vec<Env>) -> EnvIds {
    let mut ids = EnvIds {
        principal: Vec::with_capacity(envs.len()),
        action: Vec::with_capacity(envs.len()),
        resource: Vec::with_capacity(envs.len()),
        context: Vec::with_capacity(envs.len()),
    };
    let mut rp = Vec::new();
    let mut ra = Vec::new();
    let mut rr = Vec::new();
    let mut rc = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= envs.len(), ids.principal.len() == i, ids.action.len() == i,
            ids.resource.len() == i, ids.context.len() == i,
        decreases envs.len() - i
    ))]
    while i < envs.len() {
        let p = intern(envs, 0, i, &mut rp);
        let a = intern(envs, 1, i, &mut ra);
        let r = intern(envs, 2, i, &mut rr);
        let c = intern(envs, 3, i, &mut rc);
        ids.principal.push(p);
        ids.action.push(a);
        ids.resource.push(r);
        ids.context.push(c);
        i += 1;
    }
    ids
}

/// Field `ids` of environments `i` and `j` have the same number, or `on` is `false`.
pub fn ids_agree_one(ids: &Vec<usize>, on: bool, i: usize, j: usize) -> bool {
    !on || get0(ids, i) == get0(ids, j)
}

/// The projections of environments `i` and `j` agree on the fields of `vs` (`projAgree`, on
/// the numbers of `ids`).
pub fn ids_agree(ids: &EnvIds, vs: &VarSet, i: usize, j: usize) -> bool {
    ids_agree_one(&ids.principal, vs.principal, i, j)
        && ids_agree_one(&ids.action, vs.action, i, j)
        && ids_agree_one(&ids.resource, vs.resource, i, j)
        && ids_agree_one(&ids.context, vs.context, i, j)
}

/// The row of `canonTab` for `code`: environment `i` gets the least environment that agrees
/// with it. The environments that are the least of their projection are `reps`, in order, so
/// the first of them that agrees is that environment.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.len() == n))]
pub fn canon_row(ids: &EnvIds, code: usize, n: usize) -> Vec<usize> {
    let vs = vs_of_code(code);
    let mut row = Vec::with_capacity(n);
    let mut reps: Vec<usize> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, row.len() == i,
        decreases n - i
    ))]
    while i < n {
        let mut found = i;
        let mut is_new = true;
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant j <= reps.len(),
            decreases reps.len() - j
        ))]
        while j < reps.len() {
            if ids_agree(ids, &vs, i, reps[j]) {
                found = reps[j];
                is_new = false;
                break;
            }
            j += 1;
        }
        if is_new {
            reps.push(i);
        }
        row.push(found);
        i += 1;
    }
    row
}

/// `canonTab` (`MergedTyping.lean:620`): the 16 rows, by `VarSet.code`.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.len() == 16))]
pub fn canon_tab(ids: &EnvIds, n: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::with_capacity(16);
    let mut c = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant c <= 16, out.len() == c,
        decreases 16 - c
    ))]
    while c < 16 {
        out.push(canon_row(ids, c, n));
        c += 1;
    }
    out
}

/// `canonTab` of the environments.
pub fn canon_of_envs(envs: &Vec<Env>) -> Vec<Vec<usize>> {
    canon_tab(&env_ids(envs), envs.len())
}

/// `capsEq` (`MergedTyping.lean:628`): the lists are equal.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn caps_eq(a: &Vec<Cap>, b: &Vec<Cap>) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(), a.len() == b.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        if !cap_eq(&a[i], &b[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Entry `k` of row `code` of `canon`, or 0 out of range (`canonRow canon vs`, `getD`).
pub fn canon_at(canon: &Vec<Vec<usize>>, code: usize, k: usize) -> usize {
    if code < canon.len() {
        get0(&canon[code], k)
    } else {
        0
    }
}

/// Entry `r` of `sts` is live, with canon number `n` in `row` and capabilities `c`.
fn same_key(
    canon: &Vec<Vec<usize>>,
    code: usize,
    idx: &Vec<usize>,
    sts: &Vec<In>,
    r: usize,
    n: usize,
    c: &Vec<Cap>,
) -> bool {
    if r < sts.len() {
        match &sts[r] {
            In::Dead => false,
            In::Live(_, c2) => canon_at(canon, code, get0(idx, r)) == n && caps_eq(c, c2),
        }
    } else {
        false
    }
}

/// The first class of `reps` (the entries that start a class) with the key `(n, c)`.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r matches Some(k) ==> k < reps.len()))]
fn scan_classes(
    canon: &Vec<Vec<usize>>,
    code: usize,
    idx: &Vec<usize>,
    sts: &Vec<In>,
    reps: &Vec<usize>,
    n: usize,
    c: &Vec<Cap>,
) -> Option<usize> {
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= reps.len(),
        decreases reps.len() - j
    ))]
    while j < reps.len() {
        if same_key(canon, code, idx, sts, reps[j], n, c) {
            return Some(j);
        }
        j += 1;
    }
    None
}

/// The class of an entry with canon number `n` and capabilities `c`, if there is one, and
/// whether `n` has no class yet in `slot` (the entry then starts the class of `n`).
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.0 matches Some(k) ==> k < reps.len()))]
fn find_hit(
    canon: &Vec<Vec<usize>>,
    code: usize,
    idx: &Vec<usize>,
    sts: &Vec<In>,
    reps: &Vec<usize>,
    slot: &Vec<Option<usize>>,
    n: usize,
    c: &Vec<Cap>,
) -> (Option<usize>, bool) {
    if n < slot.len() {
        let sl = slot[n];
        match sl {
            None => (None, true),
            Some(h) => {
                if h < reps.len() && same_key(canon, code, idx, sts, reps[h], n, c) {
                    (Some(h), false)
                } else {
                    (scan_classes(canon, code, idx, sts, reps, n, c), false)
                }
            }
        }
    } else {
        (scan_classes(canon, code, idx, sts, reps, n, c), false)
    }
}

/// The class of entry `i` given the classes `reps` of the entries before it: an existing class,
/// or `reps.len()` for a new one (`slot` and `dead`, the class of the dead entries if any, are
/// updated for it).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i < sts.len()
    ensures final(slot).len() == old(slot).len()
))]
fn class_of(
    canon: &Vec<Vec<usize>>,
    code: usize,
    idx: &Vec<usize>,
    sts: &Vec<In>,
    i: usize,
    reps: &Vec<usize>,
    slot: &mut Vec<Option<usize>>,
    dead: &mut Option<usize>,
) -> usize {
    match &sts[i] {
        In::Dead => match *dead {
            Some(k) => k,
            None => {
                let k = reps.len();
                *dead = Some(k);
                k
            }
        },
        In::Live(_, c) => {
            let n = canon_at(canon, code, get0(idx, i));
            let (hit, fresh) = find_hit(canon, code, idx, sts, reps, slot, n, c);
            match hit {
                Some(k) => k,
                None => {
                    if fresh && n < slot.len() {
                        slot[n] = Some(reps.len());
                    }
                    reps.len()
                }
            }
        }
    }
}

/// `groupFirstFit` (`MergedTyping.lean:652`) of `keysOf (canonRow canon vs) sts idx`: the
/// representatives (the entries that are the first of their key) and, per entry, its class.
/// The key of a dead entry is shared by all dead entries; the key of a live one is the canon
/// number of its environment and its capabilities. `slot[n]` is the first class with canon
/// number `n` (kept for more than 16 entries, else the classes are scanned); a hit with equal capabilities is the
/// answer, else the classes are scanned in order. `nenv` is the number of environments (an upper bound of the canon numbers).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.1.len() == sts.len(),
        forall|j: int| 0 <= j < r.0.len() ==> (#[trigger] r.0@[j]) < sts.len()
))]
pub fn group_first_fit(
    vs: &VarSet,
    canon: &Vec<Vec<usize>>,
    nenv: usize,
    idx: &Vec<usize>,
    sts: &Vec<In>,
) -> (Vec<usize>, Vec<usize>) {
    let code = vs_code(vs);
    let ns = if sts.len() > 16 { nenv } else { 0 };
    let mut slot: Vec<Option<usize>> = Vec::with_capacity(ns);
    let mut s = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant s <= ns, slot.len() == s,
        decreases ns - s
    ))]
    while s < ns {
        slot.push(None);
        s += 1;
    }
    let mut reps: Vec<usize> = Vec::with_capacity(sts.len());
    let mut own: Vec<usize> = Vec::with_capacity(sts.len());
    let mut dead: Option<usize> = None;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= sts.len(), own.len() == i, slot.len() == ns,
            forall|j: int| 0 <= j < reps.len() ==> (#[trigger] reps@[j]) < i,
        decreases sts.len() - i
    ))]
    while i < sts.len() {
        let k = class_of(canon, code, idx, sts, i, &reps, &mut slot, &mut dead);
        own.push(k);
        if k == reps.len() {
            reps.push(i);
        }
        i += 1;
    }
    (reps, own)
}
