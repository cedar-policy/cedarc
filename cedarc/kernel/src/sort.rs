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

//! `List.mergeSort` of core Lean (`Init/Data/List/Sort/Basic.lean`), on a `Vec`: the same
//! split (the first half one longer when the length is odd) and the same `merge`, so the
//! result is the one Lean computes for any comparator, stable or not.

use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The comparator `le` of a sort, and a copy of an element (the sort returns new vectors).
pub trait Le<T> {
    fn le(&self, x: &T, y: &T) -> bool;
    fn dup(&self, x: &T) -> T;
}

/// `List.merge xs ys le`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn merge<T, L: Le<T>>(le: &L, xs: &Vec<T>, ys: &Vec<T>) -> Vec<T> {
    let mut out = Vec::new();
    let mut i = 0;
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(), j <= ys.len(),
        decreases xs.len() + ys.len() - i - j
    ))]
    while i < xs.len() && j < ys.len() {
        if le.le(&xs[i], &ys[j]) {
            out.push(le.dup(&xs[i]));
            i += 1;
        } else {
            out.push(le.dup(&ys[j]));
            j += 1;
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases xs.len() - i
    ))]
    while i < xs.len() {
        out.push(le.dup(&xs[i]));
        i += 1;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= ys.len(),
        decreases ys.len() - j
    ))]
    while j < ys.len() {
        out.push(le.dup(&ys[j]));
        j += 1;
    }
    out
}

/// `List.mergeSort (xs.extract lo hi) le`: a list of at most one element is returned as
/// is; a longer one is split after its first `(n+1)/2` elements (`splitInTwo`), and the
/// sorted halves are merged.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires lo <= hi, hi <= xs.len(),
    decreases hi - lo
))]
pub fn sort_range<T, L: Le<T>>(le: &L, xs: &Vec<T>, lo: usize, hi: usize) -> Vec<T> {
    if hi - lo <= 1 {
        let mut out = Vec::new();
        if lo < hi {
            out.push(le.dup(&xs[lo]));
        }
        out
    } else {
        let n = hi - lo;
        let mid = lo + (n - n / 2);
        let l = sort_range(le, xs, lo, mid);
        let r = sort_range(le, xs, mid, hi);
        merge(le, &l, &r)
    }
}

/// `List.mergeSort xs le`.
pub fn merge_sort<T, L: Le<T>>(le: &L, xs: &Vec<T>) -> Vec<T> {
    sort_range(le, xs, 0, xs.len())
}
