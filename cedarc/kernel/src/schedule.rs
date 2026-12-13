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

//! `CedarcSpec/Exec/Schedule.lean` (33-85): the order of the items of each leaf of a tree
//! (`scheduleLeaf`, `mapLeaves`, `schedule`) and the items of a leaf the decision program
//! runs (`cut`, `runForbids`, `runPermits`).
//!
//! `mapLeaves` is only applied to `scheduleLeaf` and is ported at that function. The `allow`
//! and `stops` of `cut`, `runForbids` and `runPermits` are the trait `Phase`.

use crate::tree::*;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `mapLeaves scheduleLeaf` (`Schedule.lean:53`). `scheduleLeaf` (`Schedule.lean:49`) is the
/// identity, so `mapLeaves scheduleLeaf` is too, and the tree is returned as it is.
pub fn map_leaves(t: Tree) -> Tree {
    t
}

/// `schedule` (`Schedule.lean:81`).
pub fn schedule(t: Tree) -> Tree {
    map_leaves(t)
}

/// The `allow` (the effect is `permit`) and `stops` (always satisfied) of an item.
pub trait Phase {
    fn allow(&self, it: &Item) -> bool;
    fn stops(&self, it: &Item) -> bool;
}

/// `cut stops` (`Schedule.lean:89`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn cut<P: Phase>(p: &P, l: &Vec<Item>) -> Vec<Item> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= l.len(),
        decreases l.len() - i
    ))]
    while i < l.len() {
        out.push(clone_item(&l[i]));
        if p.stops(&l[i]) {
            return out;
        }
        i += 1;
    }
    out
}

/// `L.filter (allow · == a)`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn with_effect<P: Phase>(p: &P, a: bool, l: &Vec<Item>) -> Vec<Item> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= l.len(),
        decreases l.len() - i
    ))]
    while i < l.len() {
        if p.allow(&l[i]) == a {
            out.push(clone_item(&l[i]));
        }
        i += 1;
    }
    out
}

/// `runForbids allow stops` (`Schedule.lean:95`).
pub fn run_forbids<P: Phase>(p: &P, l: &Vec<Item>) -> Vec<Item> {
    cut(p, &with_effect(p, false, l))
}

/// `runPermits allow stops` (`Schedule.lean:100`).
pub fn run_permits<P: Phase>(p: &P, l: &Vec<Item>) -> Vec<Item> {
    cut(p, &with_effect(p, true, l))
}
