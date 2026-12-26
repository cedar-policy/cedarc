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

//! `Policy.toExpr` and the scope and condition expressions it is built from
//! (`Cedar/Spec/Policy.lean:85-135`).

use crate::clone::*;
use crate::types::*;
use alloc::rc::Rc;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `Var.eqEntityUID` (`Policy.lean:85`).
pub fn var_eq_entity_uid(v: &RequestVar, uid: &Uid) -> Expr {
    Expr::BinaryApp(
        BinaryOp::Eq,
        Rc::new(Expr::Var(clone_var(v))),
        Rc::new(Expr::Lit(Prim::Uid(clone_uid(uid)))),
    )
}

/// `Var.inEntityUID` (`Policy.lean:88`).
pub fn var_in_entity_uid(v: &RequestVar, uid: &Uid) -> Expr {
    Expr::BinaryApp(
        BinaryOp::Mem,
        Rc::new(Expr::Var(clone_var(v))),
        Rc::new(Expr::Lit(Prim::Uid(clone_uid(uid)))),
    )
}

/// `Var.isEntityType` (`Policy.lean:91`).
pub fn var_is_entity_type(v: &RequestVar, ety: &Name) -> Expr {
    Expr::UnaryApp(
        UnaryOp::Is(clone_name(ety)),
        Rc::new(Expr::Var(clone_var(v))),
    )
}

/// `Scope.toExpr` (`Policy.lean:94`).
pub fn scope_to_expr(s: &Scope, v: &RequestVar) -> Expr {
    match s {
        Scope::Any => Expr::Lit(Prim::Bool(true)),
        Scope::Eq(uid) => var_eq_entity_uid(v, uid),
        Scope::Mem(uid) => var_in_entity_uid(v, uid),
        Scope::Is(ety) => var_is_entity_type(v, ety),
        Scope::IsMem(ety, uid) => Expr::And(
            Rc::new(var_is_entity_type(v, ety)),
            Rc::new(var_in_entity_uid(v, uid)),
        ),
    }
}

/// `PrincipalScope.toExpr` (`Policy.lean:102`) on the scope inside the `PrincipalScope`.
pub fn principal_scope_to_expr(s: &Scope) -> Expr {
    scope_to_expr(s, &RequestVar::Principal)
}

/// `ResourceScope.toExpr` (`Policy.lean:105`) on the scope inside the `ResourceScope`.
pub fn resource_scope_to_expr(s: &Scope) -> Expr {
    scope_to_expr(s, &RequestVar::Resource)
}

/// `es.map (fun e => .lit (.entityUID e))` of `ActionScope.toExpr`.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.len() == es.len()))]
pub fn uid_lits(es: &Vec<Uid>) -> Vec<Expr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= es.len(), out.len() == i,
        decreases es.len() - i
    ))]
    while i < es.len() {
        out.push(Expr::Lit(Prim::Uid(clone_uid(&es[i]))));
        i += 1;
    }
    out
}

/// `ActionScope.toExpr` (`Policy.lean:108`).
pub fn action_scope_to_expr(s: &ActionScope) -> Expr {
    match s {
        ActionScope::ActionScope(s) => scope_to_expr(s, &RequestVar::Action),
        ActionScope::ActionInAny(es) => Expr::BinaryApp(
            BinaryOp::Mem,
            Rc::new(Expr::Var(RequestVar::Action)),
            Rc::new(Expr::Set(uid_lits(es))),
        ),
    }
}

/// `Condition.toExpr` (`Policy.lean:114`).
pub fn condition_to_expr(c: &Condition) -> Expr {
    match c.kind {
        ConditionKind::When => clone_expr(&c.body),
        ConditionKind::Unless => Expr::UnaryApp(UnaryOp::Not, Rc::new(clone_expr(&c.body))),
    }
}

/// `Conditions.toExpr` (`Policy.lean:120`): the fold over `cs.reverse`, from the last
/// condition to the first.
pub fn conditions_to_expr(cs: &Vec<Condition>) -> Expr {
    if cs.len() == 0 {
        Expr::Lit(Prim::Bool(true))
    } else {
        let mut acc = condition_to_expr(&cs[cs.len() - 1]);
        let mut i = cs.len() - 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i < cs.len(),
            decreases i
        ))]
        while i > 0 {
            i -= 1;
            acc = Expr::And(Rc::new(condition_to_expr(&cs[i])), Rc::new(acc));
        }
        acc
    }
}

/// `Policy.toExpr` (`Policy.lean:126`).
pub fn policy_to_expr(p: &Policy) -> Expr {
    Expr::And(
        Rc::new(principal_scope_to_expr(&p.principal_scope)),
        Rc::new(Expr::And(
            Rc::new(action_scope_to_expr(&p.action_scope)),
            Rc::new(Expr::And(
                Rc::new(resource_scope_to_expr(&p.resource_scope)),
                Rc::new(conditions_to_expr(&p.condition)),
            )),
        )),
    )
}
