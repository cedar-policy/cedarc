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

use crate::clone::*;
use crate::types::*;
use alloc::rc::Rc;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The `f` of `substituteAction uid` (`Validator.lean:194-197`).
pub fn subst_var(uid: &Uid, v: &Var) -> Expr {
    match v {
        Var::Action => Expr::Lit(Prim::Uid(clone_uid(uid))),
        _ => Expr::Var(clone_var(v)),
    }
}

/// `substituteAction uid x`: `mapOnVars` (`Validator.lean:150`) with `f = subst_var uid`.
#[cfg_attr(verus_keep_ghost, verus_spec(decreases x))]
pub fn substitute_action(uid: &Uid, x: &Expr) -> Expr {
    match x {
        Expr::Lit(p) => Expr::Lit(clone_prim(p)),
        Expr::Var(v) => subst_var(uid, v),
        Expr::Ite(a, b, c) => Expr::Ite(
            Rc::new(substitute_action(uid, a)),
            Rc::new(substitute_action(uid, b)),
            Rc::new(substitute_action(uid, c)),
        ),
        Expr::And(a, b) => Expr::And(
            Rc::new(substitute_action(uid, a)),
            Rc::new(substitute_action(uid, b)),
        ),
        Expr::Or(a, b) => Expr::Or(
            Rc::new(substitute_action(uid, a)),
            Rc::new(substitute_action(uid, b)),
        ),
        Expr::UnaryApp(o, a) => {
            Expr::UnaryApp(clone_unary_op(o), Rc::new(substitute_action(uid, a)))
        }
        Expr::BinaryApp(o, a, b) => Expr::BinaryApp(
            clone_binary_op(o),
            Rc::new(substitute_action(uid, a)),
            Rc::new(substitute_action(uid, b)),
        ),
        Expr::HasAttr(a, s) => Expr::HasAttr(Rc::new(substitute_action(uid, a)), clone_bytes(s)),
        Expr::ExtHasAttr(a, s, l) => Expr::ExtHasAttr(
            Rc::new(substitute_action(uid, a)),
            clone_bytes(s),
            clone_path(l),
        ),
        Expr::GetAttr(a, s) => Expr::GetAttr(Rc::new(substitute_action(uid, a)), clone_bytes(s)),
        Expr::Set(xs) => Expr::Set(substitute_action_list(uid, xs)),
        Expr::Record(axs) => Expr::Record(substitute_action_rec(uid, axs)),
        Expr::Call(f, xs) => Expr::Call(clone_ext_fun(f), substitute_action_list(uid, xs)),
    }
}

/// The `xs.map₁ (mapOnVars f ·)` of the `set` and `call` cases.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.len() == xs.len()
    decreases xs
))]
pub fn substitute_action_list(uid: &Uid, xs: &Vec<Expr>) -> Vec<Expr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(), out.len() == i,
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        proof! { assert(decreases_to!(xs => xs[i as int])); }
        out.push(substitute_action(uid, &xs[i]));
        i += 1;
    }
    out
}

/// The `axs.map₂ (fun (a, x) => (a, mapOnVars f x))` of the `record` case.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.len() == axs.len()
    decreases axs
))]
pub fn substitute_action_rec(uid: &Uid, axs: &Vec<(Vec<u8>, Expr)>) -> Vec<(Vec<u8>, Expr)> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= axs.len(), out.len() == i,
        decreases axs.len() - i
    ))]
    while i < axs.len() {
        let p = &axs[i];
        proof! { assert(decreases_to!(axs => axs[i as int])); }
        out.push((clone_bytes(&p.0), substitute_action(uid, &p.1)));
        i += 1;
    }
    out
}

/// `Merged.subst env x` (`MergedTyping.lean:43`).
pub fn subst(env: &Env, x: &Expr) -> Expr {
    substitute_action(&env.reqty.action, x)
}
