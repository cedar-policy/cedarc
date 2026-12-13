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

//! The entity index lookups of `crate::index`, with one range check per key comparison.
//!
//! `words_cmp` takes the two ranges as subslices once and reads each word from them, where the
//! kernel's reads each word with `rd_u64`, which checks its range again. The lookups are the
//! kernel's (same probes, same order); each has the contract of its kernel counterpart:
//! `spec_words_cmp`, `spec_cmp_at`, `spec_find`, `spec_find_hint`, `spec_entity_hint`,
//! `spec_entity`, `spec_anc_find` of `crate::index`.

use alloc::vec::Vec;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::index::{SortedIndex, fingerprint, flag_at, rd_at, rd64_at};
#[cfg(verus_keep_ghost)]
use crate::index::{
    spec_anc_find, spec_anc_from, spec_cmp_at, spec_entity, spec_entity_hint, spec_find,
    spec_find_from, spec_find_hint, spec_fingerprint, spec_key, spec_words_cmp,
    spec_words_cmp_from,
};
#[cfg(verus_keep_ghost)]
use crate::mem::spec_rd_u64;

#[cfg(verus_keep_ghost)]
verus! {
/// Reading at `i` in a subrange of `s` that starts at `o` is reading at `o + i` in `s`.
proof fn lemma_rd_u64_sub(s: Seq<u8>, o: int, n: int, i: int)
    requires 0 <= o, 0 <= i, o + n <= s.len(), i + 8 <= n,
    ensures spec_rd_u64(s.subrange(o, o + n), i) == spec_rd_u64(s, o + i),
{
    let t = s.subrange(o, o + n);
    assert(t[i] == s[o + i]);
    assert(t[i + 1] == s[o + i + 1]);
    assert(t[i + 2] == s[o + i + 2]);
    assert(t[i + 3] == s[o + i + 3]);
    assert(t[i + 4] == s[o + i + 4]);
    assert(t[i + 5] == s[o + i + 5]);
    assert(t[i + 6] == s[o + i + 6]);
    assert(t[i + 7] == s[o + i + 7]);
}
}

/// The little-endian word at `t[i..i+8]`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i + 8 <= t.len()
    ensures r == spec_rd_u64(t@, i as int)
))]
#[inline(always)]
fn word_at(t: &[u8], i: usize) -> u64 {
    let u = &t[i..i + 8];
    (u[0] as u64)
        | ((u[1] as u64) << 8)
        | ((u[2] as u64) << 16)
        | ((u[3] as u64) << 24)
        | ((u[4] as u64) << 32)
        | ((u[5] as u64) << 40)
        | ((u[6] as u64) << 48)
        | ((u[7] as u64) << 56)
}

/// `crate::index::words_cmp`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == spec_words_cmp(s1@, o1 as int, s2@, o2 as int, n as int)
))]
#[inline(always)]
pub fn words_cmp(s1: &Vec<u8>, o1: usize, s2: &Vec<u8>, o2: usize, n: usize) -> u8 {
    if n < 8 || n > s1.len() || o1 > s1.len() - n || n > s2.len() || o2 > s2.len() - n {
        return 3;
    }
    let a = &s1.as_slice()[o1..o1 + n];
    let b = &s2.as_slice()[o2..o2 + n];
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n, a.len() == n, b.len() == n, n <= s1.len(), o1 <= s1.len() - n,
            n <= s2.len(), o2 <= s2.len() - n,
            a@ == s1@.subrange(o1 as int, o1 + n), b@ == s2@.subrange(o2 as int, o2 + n),
            spec_words_cmp_from(s1@, o1 as int, s2@, o2 as int, n as int, 0)
                == spec_words_cmp_from(s1@, o1 as int, s2@, o2 as int, n as int, i as int),
        decreases n - i
    ))]
    while 8 <= n - i {
        proof! {
            lemma_rd_u64_sub(s1@, o1 as int, n as int, i as int);
            lemma_rd_u64_sub(s2@, o2 as int, n as int, i as int);
        }
        let x = word_at(a, i);
        let y = word_at(b, i);
        if x < y {
            return 0;
        }
        if x > y {
            return 2;
        }
        i += 8;
    }
    1
}

/// `SortedIndex::cmp_at`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i < usize::MAX
    ensures r == spec_cmp_at(ix, i as int, q, s@, o as int, n as int)
))]
#[inline(always)]
pub fn cmp_at(ix: &SortedIndex, i: usize, q: u64, s: &Vec<u8>, o: usize, n: usize) -> u8 {
    let f = rd64_at(&ix.fps, i);
    if f < q {
        return 0;
    }
    if f > q {
        return 2;
    }
    let (p, m) = ix.key(i);
    if m < n {
        return 0;
    }
    if m > n {
        return 2;
    }
    words_cmp(&ix.keys, p, s, o, n)
}

/// `SortedIndex::find`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == spec_find(ix, s@, o as int, n as int)
))]
pub fn find(ix: &SortedIndex, s: &Vec<u8>, o: usize, n: usize) -> Option<u32> {
    let len = ix.has_data.len();
    let q = fingerprint(s, o, n);
    let mut lo: usize = 0;
    let mut hi: usize = if len <= u32::MAX as usize { len } else { 0 };
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant lo <= hi, hi <= u32::MAX,
            spec_find_from(ix, q, s@, o as int, n as int, lo as int, hi as int)
                == spec_find(ix, s@, o as int, n as int),
        decreases hi - lo
    ))]
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let c = cmp_at(ix, mid, q, s, o, n);
        if c == 1 {
            return Some(mid as u32);
        } else if c == 0 {
            lo = mid + 1;
        } else if c == 2 {
            hi = mid;
        } else {
            return None;
        }
    }
    None
}

/// `SortedIndex::find_hint`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == spec_find_hint(ix, hint, s@, o as int, n as int)
))]
#[inline(always)]
pub fn find_hint(ix: &SortedIndex, hint: u32, s: &Vec<u8>, o: usize, n: usize) -> Option<u32> {
    let h = hint as usize;
    if h < ix.has_data.len() && cmp_at(ix, h, fingerprint(s, o, n), s, o, n) == 1 {
        Some(hint)
    } else {
        find(ix, s, o, n)
    }
}

/// `SortedIndex::entity_hint`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == spec_entity_hint(ix, hint, s@, o as int, n as int)
))]
#[inline(always)]
pub fn entity_hint(ix: &SortedIndex, hint: u32, s: &Vec<u8>, o: usize, n: usize) -> Option<u32> {
    let i = match find_hint(ix, hint, s, o, n) {
        Some(i) => i,
        None => return None,
    };
    if flag_at(&ix.has_data, i as usize) {
        Some(i)
    } else {
        None
    }
}

/// `Entities::entity` of the index.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == spec_entity(ix, s@, o as int, n as int)
))]
#[inline(always)]
pub fn entity(ix: &SortedIndex, s: &Vec<u8>, o: usize, n: usize) -> Option<u32> {
    let i = match find(ix, s, o, n) {
        Some(i) => i,
        None => return None,
    };
    if flag_at(&ix.has_data, i as usize) {
        Some(i)
    } else {
        None
    }
}

/// `SortedIndex::anc_find`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == spec_anc_find(ix, id, s@, o as int, n as int)
))]
pub fn anc_find(ix: &SortedIndex, id: u32, s: &Vec<u8>, o: usize, n: usize) -> bool {
    let i = id as usize;
    let lo0 = rd_at(&ix.anc_start, i) as usize;
    let hi0 = rd_at(&ix.anc_start, i + 1) as usize;
    let q = fingerprint(s, o, n);
    let mut lo: usize = lo0;
    let mut hi: usize = if hi0 <= ix.ancs.len() {
        hi0
    } else {
        ix.ancs.len()
    };
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant hi <= ix.ancs.len(),
            spec_anc_from(ix, q, s@, o as int, n as int, lo as int, hi as int)
                == spec_anc_find(ix, id, s@, o as int, n as int),
        decreases hi - lo
    ))]
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let c = cmp_at(ix, ix.ancs[mid] as usize, q, s, o, n);
        if c == 1 {
            return true;
        } else if c == 0 {
            lo = mid + 1;
        } else if c == 2 {
            hi = mid;
        } else {
            return false;
        }
    }
    false
}
