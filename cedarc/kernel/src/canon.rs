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

//! `Map.make` on record types (`Cedar/Data/Map.lean:43`): `List.canonicalize Prod.fst`
//! (`Cedar/Data/List.lean:34,51`), an insertion sort on the attribute that keeps, of two
//! fields with the same attribute, the one earlier in the input. Attributes are compared
//! as byte strings; on UTF-8 this is the order `<` of Lean's `String`.

use crate::clone::*;
use crate::types::*;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `a < b` on the UTF-8 bytes: lexicographic, a proper prefix is smaller.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn bytes_lt(a: &Vec<u8>, b: &Vec<u8>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len(),
        decreases a.len() - i
    ))]
    while i < a.len() {
        if i >= b.len() {
            return false;
        }
        if a[i] != b[i] {
            return a[i] < b[i];
        }
        i += 1;
    }
    i < b.len()
}

/// The index of the first field of `xs` whose attribute is not smaller than `a`.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r <= xs.len()))]
pub fn canon_pos(xs: &Vec<Field>, a: &Vec<u8>) -> usize {
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= xs.len(),
        decreases xs.len() - j
    ))]
    while j < xs.len() {
        if !bytes_lt(&xs[j].attr, a) {
            return j;
        }
        j += 1;
    }
    j
}

/// `List.insertCanonical Prod.fst x xs`: `x` before the first field whose attribute is
/// larger, or in place of the field with the same attribute.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn insert_canonical(x: &Field, xs: &Vec<Field>) -> Vec<Field> {
    let j = canon_pos(xs, &x.attr);
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= j, j <= xs.len(),
        decreases j - i
    ))]
    while i < j {
        out.push(clone_field(&xs[i]));
        i += 1;
    }
    out.push(clone_field(x));
    let mut k = j;
    if j < xs.len() {
        if !bytes_lt(&x.attr, &xs[j].attr) {
            k = j + 1;
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= xs.len(),
        decreases xs.len() - k
    ))]
    while k < xs.len() {
        out.push(clone_field(&xs[k]));
        k += 1;
    }
    out
}

/// `List.canonicalize Prod.fst xs`: `insertCanonical` of each field, from the last to the
/// first.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn canonicalize(xs: &Vec<Field>) -> Vec<Field> {
    let mut acc = Vec::new();
    let mut i = xs.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= xs.len(),
        decreases i
    ))]
    while i > 0 {
        acc = insert_canonical(&xs[i - 1], &acc);
        i -= 1;
    }
    acc
}
