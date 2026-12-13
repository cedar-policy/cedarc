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

//! The rewrites of the optimization passes `dedupConj` (level 0) and `dropDominated` (level 1)
//! (`CedarcSpec/Exec/Rewrite.lean`).
//!
//! `dedup_policy` deletes the conjuncts of the `when` bodies of a policy that repeat an earlier
//! one. A Lean list of seen expressions is a `Vec<Expr>` here, and the functions only ask
//! whether an expression is in it, so the order of the vector is not the order of the list: the
//! Lean function puts a new element at the front, the Rust function pushes it at the end.
//! `dedup_conj` types the result again with `merged_in`. `drop_dom` deletes an item that an
//! earlier item dominates.

use crate::clone::*;
use crate::eq::*;
use crate::err::CompileErr;
use crate::normalize::{fold_and, spine_list};
use crate::policy::*;
use crate::tree::{Item, clone_item};
use crate::types::*;
use crate::typing::merged_in;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `x ∈ l`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn mem_expr(x: &Expr, l: &Vec<Expr>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= l.len(),
        decreases l.len() - i
    ))]
    while i < l.len() {
        if expr_eq(x, &l[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// `dedupList` (`Rewrite.lean`): the conjuncts of `xs` that are not in `seen` and not earlier
/// in `xs`. `out` holds the conjuncts kept so far, which Lean puts in front of `seen`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn dedup_list(seen: &Vec<Expr>, xs: &Vec<Expr>) -> Vec<Expr> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        if !mem_expr(&xs[i], seen) && !mem_expr(&xs[i], &out) {
            out.push(clone_expr(&xs[i]));
        }
        i += 1;
    }
    out
}

/// `foldL`: `foldAnd` of the list, `true` for none.
pub fn fold_l(l: &Vec<Expr>) -> Expr {
    if l.len() == 0 {
        Expr::Lit(Prim::Bool(true))
    } else {
        fold_and(l, l.len())
    }
}

/// `dedupBody` (`Rewrite.lean`).
pub fn dedup_body(seen: &Vec<Expr>, b: &Expr) -> Expr {
    fold_l(&dedup_list(seen, &spine_list(b)))
}

/// `condSeen` (`Rewrite.lean`): the condition and, for a `when`, the conjuncts of its body.
pub fn cond_seen(c: &Condition) -> Vec<Expr> {
    let mut out = Vec::new();
    out.push(condition_to_expr(c));
    match c.kind {
        ConditionKind::When => {
            let mut sp = spine_list(&c.body);
            out.append(&mut sp);
        }
        ConditionKind::Unless => {}
    }
    out
}

/// `dedupCond` (`Rewrite.lean`).
pub fn dedup_cond(seen: &Vec<Expr>, c: &Condition) -> Condition {
    match c.kind {
        ConditionKind::When => Condition {
            kind: ConditionKind::When,
            body: dedup_body(seen, &c.body),
        },
        ConditionKind::Unless => clone_condition(c),
    }
}

/// `dedupConds` (`Rewrite.lean`). Takes `seen` by value and extends it with what each condition
/// establishes.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn dedup_conds(mut seen: Vec<Expr>, cs: &Vec<Condition>) -> Vec<Condition> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= cs.len(),
        decreases cs.len() - i
    ))]
    while i < cs.len() {
        out.push(dedup_cond(&seen, &cs[i]));
        let mut s = cond_seen(&cs[i]);
        seen.append(&mut s);
        i += 1;
    }
    out
}

/// `dedupPolicy` (`Rewrite.lean`).
pub fn dedup_policy(p: &Policy) -> Policy {
    let mut seen = Vec::new();
    seen.push(principal_scope_to_expr(&p.principal_scope));
    seen.push(action_scope_to_expr(&p.action_scope));
    seen.push(resource_scope_to_expr(&p.resource_scope));
    with_conditions(p, dedup_conds(seen, &p.condition))
}

/// `=` on `ConditionKind`.
pub fn kind_eq(a: &ConditionKind, b: &ConditionKind) -> bool {
    match a {
        ConditionKind::When => match b {
            ConditionKind::When => true,
            ConditionKind::Unless => false,
        },
        ConditionKind::Unless => match b {
            ConditionKind::When => false,
            ConditionKind::Unless => true,
        },
    }
}

/// `=` on `Condition`.
pub fn cond_eq(a: &Condition, b: &Condition) -> bool {
    kind_eq(&a.kind, &b.kind) && expr_eq(&a.body, &b.body)
}

/// `=` on `Conditions`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn conds_eq(a: &Vec<Condition>, b: &Vec<Condition>) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(), a.len() == b.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        if !cond_eq(&a[i], &b[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// `retypeWith` (`Rewrite.lean`), the `run` of the step `dedupConj`: the policy with the
/// repeated conjuncts deleted and its typing computed again; the input if nothing was deleted
/// or the result does not type.
pub fn dedup_conj(
    envs: &Vec<Env>,
    a: (Policy, MTypedExpr),
) -> Result<(Policy, MTypedExpr), CompileErr> {
    let (p, m) = a;
    let q = dedup_policy(&p);
    if conds_eq(&q.condition, &p.condition) {
        Ok((p, m))
    } else {
        match merged_in(0, &q, envs) {
            Ok(n) => Ok((q, n)),
            Err(_) => Ok((p, m)),
        }
    }
}

/// `=` on `Scope`.
pub fn scope_eq(a: &Scope, b: &Scope) -> bool {
    match a {
        Scope::Any => match b {
            Scope::Any => true,
            _ => false,
        },
        Scope::Eq(u) => match b {
            Scope::Eq(v) => uid_eq(u, v),
            _ => false,
        },
        Scope::Mem(u) => match b {
            Scope::Mem(v) => uid_eq(u, v),
            _ => false,
        },
        Scope::Is(n) => match b {
            Scope::Is(m) => name_eq(n, m),
            _ => false,
        },
        Scope::IsMem(n, u) => match b {
            Scope::IsMem(m, v) => name_eq(n, m) && uid_eq(u, v),
            _ => false,
        },
    }
}

/// `=` on `ActionScope`.
pub fn action_scope_eq(a: &ActionScope, b: &ActionScope) -> bool {
    match a {
        ActionScope::ActionScope(s) => match b {
            ActionScope::ActionScope(t) => scope_eq(s, t),
            _ => false,
        },
        ActionScope::ActionInAny(us) => match b {
            ActionScope::ActionInAny(vs) => uids_eq(us, vs),
            _ => false,
        },
    }
}

/// `=` on `Effect`.
pub fn effect_eq(a: &Effect, b: &Effect) -> bool {
    match a {
        Effect::Permit => match b {
            Effect::Permit => true,
            Effect::Forbid => false,
        },
        Effect::Forbid => match b {
            Effect::Permit => false,
            Effect::Forbid => true,
        },
    }
}

/// `c ∈ l` for conditions.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn mem_cond(c: &Condition, l: &Vec<Condition>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= l.len(),
        decreases l.len() - i
    ))]
    while i < l.len() {
        if cond_eq(c, &l[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// `q.all (· ∈ p)` for conditions.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn conds_sub(q: &Vec<Condition>, p: &Vec<Condition>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= q.len(),
        decreases q.len() - i
    ))]
    while i < q.len() {
        if !mem_cond(&q[i], p) {
            return false;
        }
        i += 1;
    }
    true
}

/// `dominates` (`Rewrite.lean`): `q` has the effect and the scopes of `p`, and each condition
/// of `q` is a condition of `p`.
pub fn dominates(q: &Policy, p: &Policy) -> bool {
    effect_eq(&q.effect, &p.effect)
        && scope_eq(&q.principal_scope, &p.principal_scope)
        && action_scope_eq(&q.action_scope, &p.action_scope)
        && scope_eq(&q.resource_scope, &p.resource_scope)
        && conds_sub(&q.condition, &p.condition)
}

/// `before.any fun q => dominates q.2.1 it.2.1` for the items before position `i` of `its`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires i < its.len()
))]
pub fn dominated_before(its: &Vec<Item>, i: usize) -> bool {
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= i, i < its.len(),
        decreases i - j
    ))]
    while j < i {
        if dominates(&its[j].policy, &its[i].policy) {
            return true;
        }
        j += 1;
    }
    false
}

/// `dropDom [] its` (`Rewrite.lean`): the items that no earlier item of `its` dominates.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn drop_dom(its: &Vec<Item>) -> Vec<Item> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= its.len(),
        decreases its.len() - i
    ))]
    while i < its.len() {
        if !dominated_before(its, i) {
            out.push(clone_item(&its[i]));
        }
        i += 1;
    }
    out
}
