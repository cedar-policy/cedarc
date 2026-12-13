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

//! `CedarcSpec/Exec/ActionHolds.lean`: whether the action scope of a policy holds for an
//! action, by the schema's action hierarchy. `mayHold` and `mustHold` take the item's
//! policy (`it.2.1`), the only part of the item they read.

use crate::comb::any_act_descendent_of;
use crate::eq::*;
use crate::lookup::act_descendent_of;
use crate::types::*;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `scopeHolds` (`ActionHolds.lean:38`).
pub fn scope_holds(acts: &Vec<ActsEntry>, a: &Uid, s: &Scope) -> bool {
    match s {
        Scope::Any => true,
        Scope::Eq(u) => uid_eq(a, u),
        Scope::Mem(u) => act_descendent_of(acts, a, u),
        Scope::Is(ety) => name_eq(ety, &a.ty),
        Scope::IsMem(ety, u) => name_eq(ety, &a.ty) && act_descendent_of(acts, a, u),
    }
}

/// `actionHolds` (`ActionHolds.lean:46`).
pub fn action_holds(acts: &Vec<ActsEntry>, a: &Uid, s: &ActionScope) -> bool {
    match s {
        ActionScope::ActionScope(sc) => scope_holds(acts, a, sc),
        ActionScope::ActionInAny(us) => any_act_descendent_of(acts, a, us),
    }
}

/// `mayHold` (`ActionHolds.lean:51`) on the item of policy `p`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn may_hold(envs: &Vec<Env>, a: &Uid, p: &Policy) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= envs.len(),
        decreases envs.len() - i
    ))]
    while i < envs.len() {
        if uid_eq(&envs[i].reqty.action, a) && action_holds(&envs[i].acts, a, &p.action_scope) {
            return true;
        }
        i += 1;
    }
    false
}

/// `envs.any (·.reqty.action == a)`: whether `a` has an environment.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn has_action(envs: &Vec<Env>, a: &Uid) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= envs.len(),
        decreases envs.len() - i
    ))]
    while i < envs.len() {
        if uid_eq(&envs[i].reqty.action, a) {
            return true;
        }
        i += 1;
    }
    false
}

/// `mustHold` (`ActionHolds.lean:55`) on the item of policy `p`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn must_hold(envs: &Vec<Env>, a: &Uid, p: &Policy) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= envs.len(),
        decreases envs.len() - i
    ))]
    while i < envs.len() {
        if uid_eq(&envs[i].reqty.action, a) && !action_holds(&envs[i].acts, a, &p.action_scope) {
            return false;
        }
        i += 1;
    }
    true
}
