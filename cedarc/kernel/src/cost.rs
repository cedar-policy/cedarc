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

//! `CedarcSpec/Exec/Cost.lean` (35-60): the cost model of the split of the full path.
//!
//! `pays_full l grp` is `paysFull L (grp.map Prod.fst)`, its only use (`FullPath.lean:120`):
//! it reads the groups of `splitTree` in place.

use crate::err::CompileErr;
use crate::irhelp::test_cost;
use crate::policy::{principal_scope_to_expr, resource_scope_to_expr};
use crate::structure::{needs_handler, safe_anns};
use crate::tree::{Group, Item};
use crate::types::*;
use crate::typing::{is_ff, type_in};
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `scopeFF` (`Cost.lean:51`).
pub fn scope_ff(env: &Env, p: &Policy) -> bool {
    is_ff(&type_in(env, &principal_scope_to_expr(&p.principal_scope)))
        || is_ff(&type_in(env, &resource_scope_to_expr(&p.resource_scope)))
}

/// `liveFor` (`Cost.lean:56`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn live_for(envs: &Vec<Env>, it: &Item) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= envs.len(),
        decreases envs.len() - i
    ))]
    while i < envs.len() {
        if !scope_ff(&envs[i], &it.policy) {
            return true;
        }
        i += 1;
    }
    false
}

/// `blockMin` (`Cost.lean:66`).
pub fn block_min(it: &Item) -> usize {
    if needs_handler(false, &it.policy) && !safe_anns(&it.typing) {
        5
    } else {
        2
    }
}

/// `((L.filter fun it => !liveFor envs it).map blockMin).sum`. `Overflow` if the sum does
/// not fit in a `usize`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn skipped_cost(l: &Vec<Item>, envs: &Vec<Env>) -> Result<usize, CompileErr> {
    let mut sum: usize = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= l.len(),
        decreases l.len() - i
    ))]
    while i < l.len() {
        if !live_for(envs, &l[i]) {
            let b = block_min(&l[i]);
            if sum > usize::MAX - b {
                return Err(CompileErr::Overflow);
            }
            sum += b;
        }
        i += 1;
    }
    Ok(sum)
}

/// `paysFull` (`Cost.lean:72`) on `grp.map Prod.fst`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn pays_full(l: &Vec<Item>, grp: &Vec<Group>) -> Result<bool, CompileErr> {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= grp.len(),
        decreases grp.len() - k
    ))]
    while k < grp.len() {
        let c = match test_cost(k, grp.len()) {
            Ok(c) => c,
            Err(e) => return Err(e),
        };
        let s = match skipped_cost(l, &(grp[k].0).1) {
            Ok(s) => s,
            Err(e) => return Err(e),
        };
        if !(c <= s) {
            return Ok(false);
        }
        k += 1;
    }
    Ok(true)
}
