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

//! `CedarcSpec/Exec/Structure.lean`: the blocks of the full program (`Cedarc.Pass`, 48-129)
//! and of the decision program (`Cedarc.DecisionPath`, 135-172).
//!
//! The function argument `tail` of `peel` is data (`Tail`): `Tail::Res(k)` for
//! `handledRes k` and `Tail::Stop(allow)` for `handledStop allow`, its two instances.

use crate::action_holds::must_hold;
use crate::clone::*;
use crate::compiler::{ann_is, anns, is_true};
use crate::ir::Code;
use crate::lookup::uids_contain;
use crate::restrict::{clone_mexpr, restrict};
use crate::tree::Item;
use crate::types::*;
use alloc::boxed::Box;
use alloc::rc::Rc;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `scopeOnly` (`Structure.lean:64`).
pub fn scope_only(p: &Policy) -> bool {
    p.condition.len() == 0
        && match &p.action_scope {
            ActionScope::ActionScope(_) => true,
            ActionScope::ActionInAny(_) => false,
        }
}

/// `dropAction` (`Structure.lean:72`).
pub fn drop_action(p: &Policy) -> Policy {
    Policy {
        id: clone_bytes(&p.id),
        effect: clone_effect(&p.effect),
        principal_scope: clone_scope(&p.principal_scope),
        action_scope: ActionScope::ActionScope(Scope::Any),
        resource_scope: clone_scope(&p.resource_scope),
        condition: clone_conditions(&p.condition),
    }
}

/// `needsHandler` (`Structure.lean:80`).
pub fn needs_handler(decided: bool, p: &Policy) -> bool {
    if decided {
        let q = drop_action(p);
        !scope_only(&q)
    } else {
        !scope_only(p)
    }
}

/// `annSafe` (`Structure.lean:86`).
pub fn ann_safe(a: &Ann) -> bool {
    match a {
        Ann::Dead => true,
        Ann::Typed(s) => match &s.reads {
            Some(r) => r.len() == 0,
            None => false,
        },
        Ann::Error => false,
    }
}

/// `safeAnns` (`Structure.lean:97`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn safe_anns(m: &MTypedExpr) -> bool {
    let xs: &Vec<Ann> = anns(m);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        if !ann_safe(&xs[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// The `tail` argument of `peel`: `handledRes k` or `handledStop allow`.
pub enum Tail {
    Res(usize),
    Stop(bool),
}

/// `tail m` for the instance `t`.
pub fn apply_tail(t: &Tail, m: &MTypedExpr) -> Code {
    match t {
        Tail::Res(k) => handled_res(*k, m),
        Tail::Stop(allow) => handled_stop(*allow, m),
    }
}

/// `peel` (`Structure.lean:107`).
#[cfg_attr(verus_keep_ghost, verus_spec(decreases m))]
pub fn peel(t: &Tail, m: &MTypedExpr) -> Code {
    match m {
        MTypedExpr::And(ml, mr, _) => {
            if is_true(ml) {
                peel(t, mr)
            } else if safe_anns(ml) {
                Code::Guard(Rc::new(clone_mexpr(ml)), Box::new(peel(t, mr)))
            } else {
                apply_tail(t, m)
            }
        }
        _ => apply_tail(t, m),
    }
}

/// `handledRes` (`Structure.lean:116`).
pub fn handled_res(k: usize, m: &MTypedExpr) -> Code {
    Code::Handle(
        Box::new(Code::Seq(
            Box::new(Code::Expr(Rc::new(clone_mexpr(m)))),
            Box::new(Code::SetRes(k)),
        )),
        Box::new(Code::SetErr(k)),
    )
}

/// `block` (`Structure.lean:123`).
pub fn block(decided: bool, it: &Item, m: &Rc<MTypedExpr>) -> Code {
    if needs_handler(decided, &it.policy) && !safe_anns(m) {
        peel(&Tail::Res(it.pos), m)
    } else {
        Code::Seq(
            Box::new(Code::Expr(Rc::clone(m))),
            Box::new(Code::SetRes(it.pos)),
        )
    }
}

/// `fullBlock` (`Structure.lean:128`).
pub fn full_block(it: &Item) -> Code {
    block(false, it, &it.typing)
}

/// `envs.map fun env => us.contains env.reqty.action`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn class_keep(envs: &Vec<Env>, us: &Vec<Uid>) -> Vec<bool> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= envs.len(),
        decreases envs.len() - i
    ))]
    while i < envs.len() {
        out.push(uids_contain(us, &envs[i].reqty.action));
        i += 1;
    }
    out
}

/// `classTyping` (`Structure.lean:133`).
pub fn class_typing(envs: &Vec<Env>, us: &Vec<Uid>, m: &MTypedExpr) -> MTypedExpr {
    restrict(&class_keep(envs, us), m)
}

/// `us.all (mustHold envs · it)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn all_must_hold(envs: &Vec<Env>, us: &Vec<Uid>, p: &Policy) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= us.len(),
        decreases us.len() - i
    ))]
    while i < us.len() {
        if !must_hold(envs, &us[i], p) {
            return false;
        }
        i += 1;
    }
    true
}

/// `classBlock` (`Structure.lean:140`).
pub fn class_block(envs: &Vec<Env>, us: &Vec<Uid>, it: &Item) -> Code {
    if all_must_hold(envs, us, &it.policy) {
        block(true, it, &Rc::new(class_typing(envs, us, &it.typing)))
    } else {
        full_block(it)
    }
}

/// `DecisionPath.annFF` (`Structure.lean:151`).
pub fn ann_ff(a: &Ann) -> bool {
    match a {
        Ann::Typed(s) => match &s.ty {
            CedarType::Bool(BoolType::FF) => true,
            _ => false,
        },
        _ => false,
    }
}

/// `DecisionPath.dropped` (`Structure.lean:159`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn dropped(it: &Item) -> bool {
    let xs: &Vec<Ann> = anns(&it.typing);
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

/// `DecisionPath.safeItem` (`Structure.lean:163`).
pub fn safe_item(it: &Item) -> bool {
    safe_anns(&it.typing)
}

/// `DecisionPath.stops` (`Structure.lean:167`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn stops(it: &Item) -> bool {
    let xs: &Vec<Ann> = anns(&it.typing);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        if !ann_is(true, &xs[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// `DecisionPath.allowOf` (`Structure.lean:170`).
pub fn allow_of(it: &Item) -> bool {
    match &it.policy.effect {
        Effect::Permit => true,
        Effect::Forbid => false,
    }
}

/// `DecisionPath.stop` (`Structure.lean:173`).
pub fn stop(allow: bool) -> Code {
    if allow {
        Code::Seq(
            Box::new(Code::Lit(true)),
            Box::new(Code::Seq(Box::new(Code::SetRes(0)), Box::new(Code::Halt))),
        )
    } else {
        Code::Halt
    }
}

/// `DecisionPath.handledStop` (`Structure.lean:178`).
pub fn handled_stop(allow: bool, m: &MTypedExpr) -> Code {
    Code::Handle(
        Box::new(Code::Seq(
            Box::new(Code::Expr(Rc::new(clone_mexpr(m)))),
            Box::new(Code::Cond(Box::new(stop(allow)), Box::new(Code::Skip))),
        )),
        Box::new(Code::Skip),
    )
}

/// `DecisionPath.block` (`Structure.lean:185`).
pub fn decision_block(it: &Item) -> Code {
    if stops(it) {
        stop(allow_of(it))
    } else if safe_item(it) {
        Code::Seq(
            Box::new(Code::Expr(Rc::clone(&it.typing))),
            Box::new(Code::Cond(
                Box::new(stop(allow_of(it))),
                Box::new(Code::Skip),
            )),
        )
    } else {
        peel(&Tail::Stop(allow_of(it)), &it.typing)
    }
}
