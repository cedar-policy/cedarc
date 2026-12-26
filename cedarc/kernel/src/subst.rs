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

//! `substituteAction` (`Cedar/Validation/Validator.lean:193`), as `mapOnVars`
//! (`Validator.lean:150`) with its `f` inlined (the kernel has no closures), and
//! `Merged.subst` (`spec/CedarcSpec/Exec/MergedTyping.lean:59`).

use crate::classes::*;
use crate::clone::*;
use crate::types::*;
use alloc::rc::Rc;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The `f` of `substituteAction uid` (`Validator.lean:194-197`).
pub fn subst_var(uid: &Uid, v: &RequestVar) -> Expr {
    match v {
        RequestVar::Action => Expr::Lit(Prim::Uid(clone_uid(uid))),
        _ => Expr::Var(clone_var(v)),
    }
}

/// `Some _` if the subtree changed.
fn changed(o: &Option<Expr>) -> bool {
    match o {
        None => false,
        Some(_) => true,
    }
}

/// The child of a rebuilt node: the substituted subtree if it changed, else `a` itself.
fn rc_or(o: Option<Expr>, a: &Rc<Expr>) -> Rc<Expr> {
    match o {
        Some(e) => Rc::new(e),
        None => Rc::clone(a),
    }
}

/// The two children of a rebuilt node, `None` if neither changed.
fn rc2(
    ra: Option<Expr>,
    rb: Option<Expr>,
    a: &Rc<Expr>,
    b: &Rc<Expr>,
) -> Option<(Rc<Expr>, Rc<Expr>)> {
    if changed(&ra) | changed(&rb) {
        Some((rc_or(ra, a), rc_or(rb, b)))
    } else {
        None
    }
}

/// The three children of a rebuilt node, `None` if none changed.
fn rc3(
    ra: Option<Expr>,
    rb: Option<Expr>,
    rc: Option<Expr>,
    a: &Rc<Expr>,
    b: &Rc<Expr>,
    c: &Rc<Expr>,
) -> Option<(Rc<Expr>, Rc<Expr>, Rc<Expr>)> {
    if changed(&ra) | changed(&rb) | changed(&rc) {
        Some((rc_or(ra, a), rc_or(rb, b), rc_or(rc, c)))
    } else {
        None
    }
}

/// `substituteAction uid x`: `mapOnVars` (`Validator.lean:150`) with `f = subst_var uid`.
/// `None` means no `action` variable occurs in `x`, so the result is `x`; a node is rebuilt
/// only if one of its children changed.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases x))]
pub fn sub_action(uid: &Uid, x: &Expr) -> Option<Expr> {
    match x {
        Expr::Lit(_) => None,
        Expr::Var(v) => match v {
            RequestVar::Action => Some(subst_var(uid, v)),
            _ => None,
        },
        Expr::Ite(a, b, c) => {
            let ra = sub_action(uid, a);
            let rb = sub_action(uid, b);
            let rc = sub_action(uid, c);
            match rc3(ra, rb, rc, a, b, c) {
                None => None,
                Some((a1, b1, c1)) => Some(Expr::Ite(a1, b1, c1)),
            }
        }
        Expr::And(a, b) => {
            let ra = sub_action(uid, a);
            let rb = sub_action(uid, b);
            match rc2(ra, rb, a, b) {
                None => None,
                Some((a1, b1)) => Some(Expr::And(a1, b1)),
            }
        }
        Expr::Or(a, b) => {
            let ra = sub_action(uid, a);
            let rb = sub_action(uid, b);
            match rc2(ra, rb, a, b) {
                None => None,
                Some((a1, b1)) => Some(Expr::Or(a1, b1)),
            }
        }
        Expr::UnaryApp(o, a) => match sub_action(uid, a) {
            None => None,
            Some(e) => Some(Expr::UnaryApp(clone_unary_op(o), Rc::new(e))),
        },
        Expr::BinaryApp(o, a, b) => {
            let ra = sub_action(uid, a);
            let rb = sub_action(uid, b);
            match rc2(ra, rb, a, b) {
                None => None,
                Some((a1, b1)) => Some(Expr::BinaryApp(clone_binary_op(o), a1, b1)),
            }
        }
        Expr::HasAttr(a, s) => match sub_action(uid, a) {
            None => None,
            Some(e) => Some(Expr::HasAttr(Rc::new(e), clone_bytes(s))),
        },
        Expr::ExtHasAttr(a, s, l) => match sub_action(uid, a) {
            None => None,
            Some(e) => Some(Expr::ExtHasAttr(Rc::new(e), clone_bytes(s), clone_path(l))),
        },
        Expr::GetAttr(a, s) => match sub_action(uid, a) {
            None => None,
            Some(e) => Some(Expr::GetAttr(Rc::new(e), clone_bytes(s))),
        },
        Expr::Set(xs) => match sub_action_list(uid, xs) {
            None => None,
            Some(v) => Some(Expr::Set(v)),
        },
        Expr::Record(axs) => match sub_action_rec(uid, axs) {
            None => None,
            Some(v) => Some(Expr::Record(v)),
        },
        Expr::Call(f, xs) => match sub_action_list(uid, xs) {
            None => None,
            Some(v) => Some(Expr::Call(clone_ext_fun(f), v)),
        },
    }
}

/// `substituteAction uid x`.
pub fn substitute_action(uid: &Uid, x: &Expr) -> Expr {
    match sub_action(uid, x) {
        Some(e) => e,
        None => clone_expr(x),
    }
}

/// The `xs.map₁ (mapOnVars f ·)` of the `set` and `call` cases, `None` if no element changed.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases xs))]
pub fn sub_action_list(uid: &Uid, xs: &Vec<Expr>) -> Option<Vec<Expr>> {
    let mut out = Vec::with_capacity(xs.len());
    let mut any = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(), out.len() == i,
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        proof! { assert(decreases_to!(xs => xs[i as int])); }
        match sub_action(uid, &xs[i]) {
            Some(e) => {
                any = true;
                out.push(e);
            }
            None => out.push(clone_expr(&xs[i])),
        }
        i += 1;
    }
    if any { Some(out) } else { None }
}

/// The `axs.map₂ (fun (a, x) => (a, mapOnVars f x))` of the `record` case, `None` if no
/// field changed.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases axs))]
pub fn sub_action_rec(uid: &Uid, axs: &Vec<(Vec<u8>, Expr)>) -> Option<Vec<(Vec<u8>, Expr)>> {
    let mut out = Vec::with_capacity(axs.len());
    let mut any = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= axs.len(), out.len() == i,
        decreases axs.len() - i
    ))]
    while i < axs.len() {
        let p = &axs[i];
        proof! { assert(decreases_to!(axs => axs[i as int])); }
        match sub_action(uid, &p.1) {
            Some(e) => {
                any = true;
                out.push((clone_bytes(&p.0), e));
            }
            None => out.push((clone_bytes(&p.0), clone_expr(&p.1))),
        }
        i += 1;
    }
    if any { Some(out) } else { None }
}

/// `Merged.subst env x` (`MergedTyping.lean:43`).
pub fn subst(env: &Env, x: &Expr) -> Expr {
    substitute_action(&env.reqty.action, x)
}

/// `sub_action uid x` where `vt` is the tree of `x` (`vtree_of x`): a subtree whose set has no
/// `action` is not visited (it has no `action` variable, so `substituteAction` keeps it).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases x))]
pub fn sub_action_vt(uid: &Uid, x: &Expr, vt: &VTree) -> Option<Expr> {
    if !vt.vs.action {
        return None;
    }
    let leaf = vt_leaf(vs_empty());
    match x {
        Expr::Lit(_) => None,
        Expr::Var(v) => match v {
            RequestVar::Action => Some(subst_var(uid, v)),
            _ => None,
        },
        Expr::Ite(a, b, c) => {
            let ra = sub_action_vt(uid, a, vt_kid(vt, 0, &leaf));
            let rb = sub_action_vt(uid, b, vt_kid(vt, 1, &leaf));
            let rc = sub_action_vt(uid, c, vt_kid(vt, 2, &leaf));
            match rc3(ra, rb, rc, a, b, c) {
                None => None,
                Some((a1, b1, c1)) => Some(Expr::Ite(a1, b1, c1)),
            }
        }
        Expr::And(a, b) => {
            let ra = sub_action_vt(uid, a, vt_kid(vt, 0, &leaf));
            let rb = sub_action_vt(uid, b, vt_kid(vt, 1, &leaf));
            match rc2(ra, rb, a, b) {
                None => None,
                Some((a1, b1)) => Some(Expr::And(a1, b1)),
            }
        }
        Expr::Or(a, b) => {
            let ra = sub_action_vt(uid, a, vt_kid(vt, 0, &leaf));
            let rb = sub_action_vt(uid, b, vt_kid(vt, 1, &leaf));
            match rc2(ra, rb, a, b) {
                None => None,
                Some((a1, b1)) => Some(Expr::Or(a1, b1)),
            }
        }
        Expr::UnaryApp(o, a) => match sub_action_vt(uid, a, vt_kid(vt, 0, &leaf)) {
            None => None,
            Some(e) => Some(Expr::UnaryApp(clone_unary_op(o), Rc::new(e))),
        },
        Expr::BinaryApp(o, a, b) => {
            let ra = sub_action_vt(uid, a, vt_kid(vt, 0, &leaf));
            let rb = sub_action_vt(uid, b, vt_kid(vt, 1, &leaf));
            match rc2(ra, rb, a, b) {
                None => None,
                Some((a1, b1)) => Some(Expr::BinaryApp(clone_binary_op(o), a1, b1)),
            }
        }
        Expr::HasAttr(a, s) => match sub_action_vt(uid, a, vt_kid(vt, 0, &leaf)) {
            None => None,
            Some(e) => Some(Expr::HasAttr(Rc::new(e), clone_bytes(s))),
        },
        Expr::ExtHasAttr(a, s, l) => match sub_action_vt(uid, a, vt_kid(vt, 0, &leaf)) {
            None => None,
            Some(e) => Some(Expr::ExtHasAttr(Rc::new(e), clone_bytes(s), clone_path(l))),
        },
        Expr::GetAttr(a, s) => match sub_action_vt(uid, a, vt_kid(vt, 0, &leaf)) {
            None => None,
            Some(e) => Some(Expr::GetAttr(Rc::new(e), clone_bytes(s))),
        },
        Expr::Set(xs) => match sub_action_list_vt(uid, xs, &vt.kids) {
            None => None,
            Some(v) => Some(Expr::Set(v)),
        },
        Expr::Record(axs) => match sub_action_rec_vt(uid, axs, &vt.kids) {
            None => None,
            Some(v) => Some(Expr::Record(v)),
        },
        Expr::Call(f, xs) => match sub_action_list_vt(uid, xs, &vt.kids) {
            None => None,
            Some(v) => Some(Expr::Call(clone_ext_fun(f), v)),
        },
    }
}

/// `sub_action_list uid xs`, `vts` the trees of the elements.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases xs))]
pub fn sub_action_list_vt(uid: &Uid, xs: &Vec<Expr>, vts: &Vec<VTree>) -> Option<Vec<Expr>> {
    let leaf = vt_leaf(vs_empty());
    let mut out = Vec::with_capacity(xs.len());
    let mut any = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(), out.len() == i,
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        proof! { assert(decreases_to!(xs => xs[i as int])); }
        match sub_action_vt(uid, &xs[i], vt_at(vts, i, &leaf)) {
            Some(e) => {
                any = true;
                out.push(e);
            }
            None => out.push(clone_expr(&xs[i])),
        }
        i += 1;
    }
    if any { Some(out) } else { None }
}

/// `sub_action_rec uid axs`, `vts` the trees of the field values.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases axs))]
pub fn sub_action_rec_vt(
    uid: &Uid,
    axs: &Vec<(Vec<u8>, Expr)>,
    vts: &Vec<VTree>,
) -> Option<Vec<(Vec<u8>, Expr)>> {
    let leaf = vt_leaf(vs_empty());
    let mut out = Vec::with_capacity(axs.len());
    let mut any = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= axs.len(), out.len() == i,
        decreases axs.len() - i
    ))]
    while i < axs.len() {
        let p = &axs[i];
        proof! { assert(decreases_to!(axs => axs[i as int])); }
        match sub_action_vt(uid, &p.1, vt_at(vts, i, &leaf)) {
            Some(e) => {
                any = true;
                out.push((clone_bytes(&p.0), e));
            }
            None => out.push((clone_bytes(&p.0), clone_expr(&p.1))),
        }
        i += 1;
    }
    if any { Some(out) } else { None }
}

/// `Merged.subst env x` with `vt` the tree of `x`.
pub fn subst_vt(env: &Env, x: &Expr, vt: &VTree) -> Expr {
    match sub_action_vt(&env.reqty.action, x, vt) {
        Some(e) => e,
        None => clone_expr(x),
    }
}
