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

//! Lookups in record types, the entity schema and the action schema.

use crate::eq::*;
use crate::types::*;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The index of the first field named `a`.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r matches Some(j) ==> j < fs.len()))]
pub fn find_field(fs: &Vec<Field>, a: &Vec<u8>) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= fs.len(),
        decreases fs.len() - i
    ))]
    while i < fs.len() {
        if bytes_eq(&fs[i].attr, a) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The index of the first entry of `ets` for `ety` (`Map.find?`).
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r matches Some(j) ==> j < ets.len()))]
pub fn find_ets(ets: &Vec<EtsEntry>, ety: &Name) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ets.len(),
        decreases ets.len() - i
    ))]
    while i < ets.len() {
        if name_eq(&ets[i].ty, ety) {
            return Some(i);
        }
        i += 1;
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn eids_contain(eids: &Vec<Vec<u8>>, e: &Vec<u8>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= eids.len(),
        decreases eids.len() - i
    ))]
    while i < eids.len() {
        if bytes_eq(&eids[i], e) {
            return true;
        }
        i += 1;
    }
    false
}

/// `ets.isValidEntityUID uid`.
pub fn valid_uid(ets: &Vec<EtsEntry>, u: &Uid) -> bool {
    match find_ets(ets, &u.ty) {
        Some(i) => match &ets[i].entry {
            Entry::Standard(_) => true,
            Entry::Enum(eids) => eids_contain(eids, &u.eid),
        },
        None => false,
    }
}

/// `acts.contains uid`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn acts_contain(acts: &Vec<ActsEntry>, u: &Uid) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= acts.len(),
        decreases acts.len() - i
    ))]
    while i < acts.len() {
        if uid_eq(&acts[i].uid, u) {
            return true;
        }
        i += 1;
    }
    false
}

/// The index of the first entry of `acts` for `u` (`Map.find?`, `Cedar/Data/Map.lean:62`).
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r matches Some(j) ==> j < acts.len()))]
pub fn find_acts(acts: &Vec<ActsEntry>, u: &Uid) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= acts.len(),
        decreases acts.len() - i
    ))]
    while i < acts.len() {
        if uid_eq(&acts[i].uid, u) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// `Set.contains us u` (`Cedar/Data/Set.lean:65`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn uids_contain(us: &Vec<Uid>, u: &Uid) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= us.len(),
        decreases us.len() - i
    ))]
    while i < us.len() {
        if uid_eq(&us[i], u) {
            return true;
        }
        i += 1;
    }
    false
}

/// `Set.contains ns n` (`Cedar/Data/Set.lean:65`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn names_contain(ns: &Vec<Name>, n: &Name) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ns.len(),
        decreases ns.len() - i
    ))]
    while i < ns.len() {
        if name_eq(&ns[i], n) {
            return true;
        }
        i += 1;
    }
    false
}

/// `us.any (EntityUID.ty · == ety)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn uids_any_ty(us: &Vec<Uid>, ety: &Name) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= us.len(),
        decreases us.len() - i
    ))]
    while i < us.len() {
        if name_eq(&us[i].ty, ety) {
            return true;
        }
        i += 1;
    }
    false
}

/// `ActionSchema.descendentOf acts u1 u2` (`Cedar/Validation/Types.lean:186`).
pub fn act_descendent_of(acts: &Vec<ActsEntry>, u1: &Uid, u2: &Uid) -> bool {
    if uid_eq(u1, u2) {
        true
    } else {
        match find_acts(acts, u1) {
            Some(i) => uids_contain(&acts[i].entry.ancestors, u2),
            None => false,
        }
    }
}

/// `ActionSchema.maybeDescendentOf acts e1 e2` (`Cedar/Validation/Types.lean:213`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn maybe_descendent_of(acts: &Vec<ActsEntry>, e1: &Name, e2: &Name) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= acts.len(),
        decreases acts.len() - i
    ))]
    while i < acts.len() {
        if name_eq(&acts[i].uid.ty, e1) && uids_any_ty(&acts[i].entry.ancestors, e2) {
            return true;
        }
        i += 1;
    }
    false
}

/// `TypeEnv.descendentOf env e1 e2` (`Cedar/Validation/Types.lean:216`).
pub fn env_descendent_of(env: &Env, e1: &Name, e2: &Name) -> bool {
    if name_eq(e1, e2) {
        true
    } else {
        match find_ets(&env.ets, e1) {
            Some(i) => match &env.ets[i].entry {
                Entry::Standard(se) => names_contain(&se.ancestors, e2),
                Entry::Enum(_) => false,
            },
            None => maybe_descendent_of(&env.acts, e1, e2),
        }
    }
}

/// `ActionSchema.actionType? acts ety` (`Cedar/Validation/Types.lean:180`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn action_type(acts: &Vec<ActsEntry>, ety: &Name) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= acts.len(),
        decreases acts.len() - i
    ))]
    while i < acts.len() {
        if name_eq(&acts[i].uid.ty, ety) {
            return true;
        }
        i += 1;
    }
    false
}
