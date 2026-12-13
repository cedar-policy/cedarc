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

//! An entity index over sorted UID keys, for the store.
//!
//! [`SortedIndex`] holds one entry per UID (an entity of the store, or a UID
//! that only occurs as a parent); the id of an entry is its position. The
//! entries are sorted by the key order: by fingerprint, then length, then the
//! full 8-byte words of the key (little-endian `u64`s), lexicographically. On
//! keys of at least 8 bytes (UID keys are) this is a strict total order: the
//! words cover the bytes before `8 * (n / 8)` and the fingerprint the last 8, so
//! the three determine the key. The lookups are binary searches in that order,
//! comparing `u64`s, not bytes; the ancestor ids of an entry are sorted, hence
//! so are their keys.
//!
//! The fields are public: the store fills them, then calls
//! [`SortedIndex::check`], which decides the invariant the lookups need. Every
//! read is total (out of range reads 0, a key out of range is not found), so the
//! lookups do not panic on an index that fails the check.

use alloc::vec::Vec;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::exec::Entities;
#[cfg(verus_keep_ghost)]
use crate::mem::spec_rd_u64;
use crate::mem::{rd_u64, uid_key};

/// The entity index: one entry per UID, sorted in the key order of the module
/// documentation; the fields give the layout.
#[derive(Clone)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, Default, PartialEq, Eq))]
pub struct SortedIndex {
    /// The key bytes of all entries, concatenated in entry order.
    pub keys: Vec<u8>,
    /// `n + 1` offsets into `keys`: entry `i` is `keys[starts[i]..starts[i+1]]`.
    pub starts: Vec<u32>,
    /// `n` fingerprints: `fps[i]` is the [`fingerprint`] of key `i`.
    pub fps: Vec<u64>,
    /// `n` flags: does entry `i` have entity data?
    pub has_data: Vec<bool>,
    /// `n` attribute record addresses (store segment; request segment in an overlay).
    pub attrs: Vec<u32>,
    /// `n` tag record addresses (store segment; request segment in an overlay).
    pub tags: Vec<u32>,
    /// `n + 1` offsets into `ancs`.
    pub anc_start: Vec<u32>,
    /// The ancestor ids of all entries, concatenated in entry order.
    pub ancs: Vec<u32>,
}

/// The number of entries above which `large` holds: looking up the principal
/// and the resource before a run pays off only on large stores.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const LARGE: usize = 256;

#[cfg(verus_keep_ghost)]
verus! {
/// Spec of `rd_at`.
pub open spec fn spec_rd_at(v: Seq<u32>, i: int) -> u32 {
    if 0 <= i < v.len() { v[i] } else { 0 }
}

/// Spec of `rd64_at`.
pub open spec fn spec_rd64_at(v: Seq<u64>, i: int) -> u64 {
    if 0 <= i < v.len() { v[i] } else { 0 }
}

/// Spec of `flag_at`.
pub open spec fn spec_flag_at(v: Seq<bool>, i: int) -> bool {
    if 0 <= i < v.len() { v[i] } else { false }
}

/// Spec of `fingerprint`.
pub open spec fn spec_fingerprint(s: Seq<u8>, o: int, n: int) -> u64 {
    if n >= 8 && 0 <= o && o <= s.len() && n <= s.len() - o {
        spec_rd_u64(s, o + n - 8)
    } else {
        0
    }
}

/// The words of `words_cmp` from the word at offset `i` on.
pub open spec fn spec_words_cmp_from(
    s1: Seq<u8>, o1: int, s2: Seq<u8>, o2: int, n: int, i: int,
) -> u8
    decreases n - i,
{
    if i < 0 || n - i < 8 {
        1
    } else {
        let x = spec_rd_u64(s1, o1 + i);
        let y = spec_rd_u64(s2, o2 + i);
        if x < y {
            0
        } else if x > y {
            2
        } else {
            spec_words_cmp_from(s1, o1, s2, o2, n, i + 8)
        }
    }
}

/// Spec of `words_cmp`: 3 if `n < 8` or a range is not in its vector, else the comparison of
/// the full words.
pub open spec fn spec_words_cmp(s1: Seq<u8>, o1: int, s2: Seq<u8>, o2: int, n: int) -> u8 {
    if n < 8 || n > s1.len() || o1 > s1.len() - n || n > s2.len() || o2 > s2.len() - n {
        3
    } else {
        spec_words_cmp_from(s1, o1, s2, o2, n, 0)
    }
}

/// Spec of `SortedIndex::key`.
pub open spec fn spec_key(ix: &SortedIndex, i: int) -> (int, int) {
    let a = spec_rd_at(ix.starts@, i) as int;
    let b = spec_rd_at(ix.starts@, i + 1) as int;
    (a, if a <= b { b - a } else { 0 })
}

/// Spec of `SortedIndex::cmp_at`.
pub open spec fn spec_cmp_at(ix: &SortedIndex, i: int, q: u64, s: Seq<u8>, o: int, n: int) -> u8 {
    let f = spec_rd64_at(ix.fps@, i);
    if f < q {
        0
    } else if f > q {
        2
    } else {
        let (p, m) = spec_key(ix, i);
        if m < n {
            0
        } else if m > n {
            2
        } else {
            spec_words_cmp(ix.keys@, p, s, o, n)
        }
    }
}

/// The binary search of `find` between the bounds `lo` and `hi`.
pub open spec fn spec_find_from(
    ix: &SortedIndex, q: u64, s: Seq<u8>, o: int, n: int, lo: int, hi: int,
) -> Option<u32>
    decreases hi - lo,
{
    if lo >= hi {
        None
    } else {
        let mid = lo + (hi - lo) / 2;
        let c = spec_cmp_at(ix, mid, q, s, o, n);
        if c == 1 {
            Some(mid as u32)
        } else if c == 0 {
            spec_find_from(ix, q, s, o, n, mid + 1, hi)
        } else if c == 2 {
            spec_find_from(ix, q, s, o, n, lo, mid)
        } else {
            None
        }
    }
}

/// Spec of `SortedIndex::find`.
pub open spec fn spec_find(ix: &SortedIndex, s: Seq<u8>, o: int, n: int) -> Option<u32> {
    let len = ix.has_data@.len() as int;
    spec_find_from(
        ix, spec_fingerprint(s, o, n), s, o, n, 0, if len <= u32::MAX as int { len } else { 0 },
    )
}

/// Spec of `SortedIndex::find_hint`.
pub open spec fn spec_find_hint(ix: &SortedIndex, hint: u32, s: Seq<u8>, o: int, n: int) -> Option<u32> {
    if (hint as int) < ix.has_data@.len()
        && spec_cmp_at(ix, hint as int, spec_fingerprint(s, o, n), s, o, n) == 1
    {
        Some(hint)
    } else {
        spec_find(ix, s, o, n)
    }
}

/// The entry `i` if it has entity data (`SortedIndex::entity_hint`, `Entities::entity`).
pub open spec fn spec_with_data(ix: &SortedIndex, r: Option<u32>) -> Option<u32> {
    match r {
        None => None,
        Some(i) => if spec_flag_at(ix.has_data@, i as int) { Some(i) } else { None },
    }
}

/// Spec of `SortedIndex::entity_hint`.
pub open spec fn spec_entity_hint(ix: &SortedIndex, hint: u32, s: Seq<u8>, o: int, n: int) -> Option<u32> {
    spec_with_data(ix, spec_find_hint(ix, hint, s, o, n))
}

/// Spec of `Entities::entity` for the index.
pub open spec fn spec_entity(ix: &SortedIndex, s: Seq<u8>, o: int, n: int) -> Option<u32> {
    spec_with_data(ix, spec_find(ix, s, o, n))
}

/// The binary search of `anc_find` on `ancs[lo..hi]`.
pub open spec fn spec_anc_from(
    ix: &SortedIndex, q: u64, s: Seq<u8>, o: int, n: int, lo: int, hi: int,
) -> bool
    decreases hi - lo,
{
    if lo >= hi || hi > ix.ancs@.len() {
        false
    } else {
        let mid = lo + (hi - lo) / 2;
        let c = spec_cmp_at(ix, ix.ancs@[mid] as int, q, s, o, n);
        if c == 1 {
            true
        } else if c == 0 {
            spec_anc_from(ix, q, s, o, n, mid + 1, hi)
        } else if c == 2 {
            spec_anc_from(ix, q, s, o, n, lo, mid)
        } else {
            false
        }
    }
}

/// Spec of `SortedIndex::anc_find`.
pub open spec fn spec_anc_find(ix: &SortedIndex, id: u32, s: Seq<u8>, o: int, n: int) -> bool {
    let lo0 = spec_rd_at(ix.anc_start@, id as int) as int;
    let hi0 = spec_rd_at(ix.anc_start@, id as int + 1) as int;
    let hi = if hi0 <= ix.ancs@.len() { hi0 } else { ix.ancs@.len() as int };
    spec_anc_from(ix, spec_fingerprint(s, o, n), s, o, n, lo0, hi)
}
}

/// `v[i]`, or 0 out of range.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == spec_rd_at(v@, i as int)))]
#[inline(always)]
pub fn rd_at(v: &Vec<u32>, i: usize) -> u32 {
    if i < v.len() { v[i] } else { 0 }
}

/// `v[i]`, or 0 out of range.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == spec_rd64_at(v@, i as int)))]
#[inline(always)]
pub fn rd64_at(v: &Vec<u64>, i: usize) -> u64 {
    if i < v.len() { v[i] } else { 0 }
}

/// The fingerprint of the bytes `s[o..o+n]`: their last 8 bytes, as a
/// little-endian `u64`, or 0 when there are fewer than 8 (or the range is not
/// in `s`). UID keys have at least 8 bytes, and their last 8 are the end of
/// the entity id.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == spec_fingerprint(s@, o as int, n as int)
))]
#[inline(always)]
pub fn fingerprint(s: &Vec<u8>, o: usize, n: usize) -> u64 {
    if n >= 8 && o <= s.len() && n <= s.len() - o {
        rd_u64(s, o + n - 8)
    } else {
        0
    }
}

/// The high 32 bits of the fingerprint of the key of the UID at `o`
/// (`mem::uid_key`), as the tables of `jmpact` store it.
#[cfg_attr(verus_keep_ghost, verus_spec(requires o < crate::mem::SEG_MAX))]
#[inline(always)]
pub fn uid_fp(s: &Vec<u8>, o: usize) -> u32 {
    let (k, n) = uid_key(s, o);
    (fingerprint(s, k, n) >> 32) as u32
}

/// Compare `s1[o1..o1+n]` and `s2[o2..o2+n]` by their full 8-byte words
/// (little-endian `u64`s at offsets 0, 8, …, below `n`), lexicographically: 0
/// if the first is smaller, 1 if the words are equal, 2 if greater, 3 if
/// `n < 8` or a range is not in its vector. With the fingerprints (the last 8
/// bytes) equal, equal words mean equal bytes.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == spec_words_cmp(s1@, o1 as int, s2@, o2 as int, n as int)
))]
#[inline(always)]
pub fn words_cmp(s1: &Vec<u8>, o1: usize, s2: &Vec<u8>, o2: usize, n: usize) -> u8 {
    if n < 8 || n > s1.len() || o1 > s1.len() - n || n > s2.len() || o2 > s2.len() - n {
        return 3;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, n <= s1.len(), o1 <= s1.len() - n, n <= s2.len(), o2 <= s2.len() - n,
            spec_words_cmp_from(s1@, o1 as int, s2@, o2 as int, n as int, 0)
                == spec_words_cmp_from(s1@, o1 as int, s2@, o2 as int, n as int, i as int),
        decreases n - i
    ))]
    while 8 <= n - i {
        let x = rd_u64(s1, o1 + i);
        let y = rd_u64(s2, o2 + i);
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

/// The key order of the index on `s1[o1..o1+n1]` and `s2[o2..o2+n2]`: the
/// fingerprints, then the lengths, then the full words (`words_cmp`); 0 if the
/// first is smaller, 1 if equal, 2 if greater, 3 if the words are not in
/// range or the keys are shorter than 8 bytes. Used for the tables of `jmpact`
/// (`exec::jmp_act`, `prog::act_sorted`).
#[inline(always)]
pub fn key_cmp(s1: &Vec<u8>, o1: usize, n1: usize, s2: &Vec<u8>, o2: usize, n2: usize) -> u8 {
    let f1 = fingerprint(s1, o1, n1);
    let f2 = fingerprint(s2, o2, n2);
    if f1 < f2 {
        0
    } else if f1 > f2 {
        2
    } else if n1 < n2 {
        0
    } else if n1 > n2 {
        2
    } else {
        words_cmp(s1, o1, s2, o2, n1)
    }
}

/// `v[i]`, or `false` out of range.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == spec_flag_at(v@, i as int)))]
#[inline(always)]
pub fn flag_at(v: &Vec<bool>, i: usize) -> bool {
    if i < v.len() { v[i] } else { false }
}

/// `v` has `n + 1` elements, is non-decreasing, and its last element is at
/// most `max`.
#[cfg_attr(verus_keep_ghost, verus_spec(requires n < usize::MAX))]
pub fn runs_ok(v: &Vec<u32>, n: usize, max: usize) -> bool {
    if v.len() != n + 1 {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, v.len() == n + 1,
        decreases n - i
    ))]
    while i < n {
        if v[i] > v[i + 1] {
            return false;
        }
        i += 1;
    }
    v[n] as usize <= max
}

/// `v[lo..hi]` is strictly increasing, with every element below `n`.
pub fn run_sorted(v: &Vec<u32>, lo: usize, hi: usize, n: usize) -> bool {
    if hi > v.len() {
        return false;
    }
    let mut j: usize = lo;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant lo <= j, hi <= v.len(),
        decreases hi - j
    ))]
    while j < hi {
        if v[j] as usize >= n {
            return false;
        }
        if j > lo {
            if v[j - 1] >= v[j] {
                return false;
            }
        }
        j += 1;
    }
    true
}

impl SortedIndex {
    /// `(offset, length)` in `keys` of the key of entry `i`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires i < usize::MAX
        ensures (r.0 as int, r.1 as int) == spec_key(self, i as int)
    ))]
    #[inline(always)]
    pub fn key(&self, i: usize) -> (usize, usize) {
        let a = rd_at(&self.starts, i) as usize;
        let b = rd_at(&self.starts, i + 1) as usize;
        (a, if a <= b { b - a } else { 0 })
    }

    /// Compare entry `i` with the bytes `s[o..o+n]` of fingerprint `q`: by
    /// fingerprint, then length, then 8-byte words (`words_cmp`). 0 if the
    /// entry is smaller, 1 if equal, 2 if greater, 3 if `n < 8` or a range is
    /// not in its vector.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires i < usize::MAX
        ensures r == spec_cmp_at(self, i as int, q, s@, o as int, n as int)
    ))]
    #[inline(always)]
    pub fn cmp_at(&self, i: usize, q: u64, s: &Vec<u8>, o: usize, n: usize) -> u8 {
        let f = rd64_at(&self.fps, i);
        if f < q {
            return 0;
        }
        if f > q {
            return 2;
        }
        let (p, m) = self.key(i);
        if m < n {
            return 0;
        }
        if m > n {
            return 2;
        }
        words_cmp(&self.keys, p, s, o, n)
    }

    /// The position of the entry with key bytes `s[o..o+n]`, by binary search
    /// on the sorted entries.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == spec_find(self, s@, o as int, n as int)
    ))]
    pub fn find(&self, s: &Vec<u8>, o: usize, n: usize) -> Option<u32> {
        // More than `u32::MAX` entries fail `check`; search none of them.
        let len = self.has_data.len();
        let q = fingerprint(s, o, n);
        let mut lo: usize = 0;
        let mut hi: usize = if len <= u32::MAX as usize { len } else { 0 };
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant lo <= hi, hi <= u32::MAX,
                spec_find_from(self, q, s@, o as int, n as int, lo as int, hi as int)
                    == spec_find(self, s@, o as int, n as int),
            decreases hi - lo
        ))]
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let c = self.cmp_at(mid, q, s, o, n);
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

    /// `find`, trying first the entry `hint`: if its key bytes are `s[o..o+n]` it is the
    /// entry (the keys are strictly increasing), else search as `find` does. The result is
    /// that of `find` for every `hint`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == spec_find_hint(self, hint, s@, o as int, n as int)
    ))]
    #[inline(always)]
    pub fn find_hint(&self, hint: u32, s: &Vec<u8>, o: usize, n: usize) -> Option<u32> {
        let h = hint as usize;
        if h < self.has_data.len() && self.cmp_at(h, fingerprint(s, o, n), s, o, n) == 1 {
            Some(hint)
        } else {
            self.find(s, o, n)
        }
    }

    /// `Entities::entity` with a hint ([`SortedIndex::find_hint`]): the entry with the key
    /// bytes `s[o..o+n]` if it has entity data. The result is that of `entity` for every
    /// `hint`.
    #[allow(clippy::question_mark)]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == spec_entity_hint(self, hint, s@, o as int, n as int)
    ))]
    #[inline(always)]
    pub fn entity_hint(&self, hint: u32, s: &Vec<u8>, o: usize, n: usize) -> Option<u32> {
        let i = match self.find_hint(hint, s, o, n) {
            Some(i) => i,
            None => return None,
        };
        if flag_at(&self.has_data, i as usize) {
            Some(i)
        } else {
            None
        }
    }

    /// Is the entry with key bytes `s[o..o+n]` an ancestor of entry `id`? The
    /// ancestor ids `ancs[anc_start[id]..anc_start[id+1]]` are increasing, and
    /// an id is a position in the key order, so their keys are increasing too:
    /// a binary search on them, comparing keys (`cmp_at`).
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == spec_anc_find(self, id, s@, o as int, n as int)
    ))]
    pub fn anc_find(&self, id: u32, s: &Vec<u8>, o: usize, n: usize) -> bool {
        let i = id as usize;
        let lo0 = rd_at(&self.anc_start, i) as usize;
        let hi0 = rd_at(&self.anc_start, i + 1) as usize;
        let q = fingerprint(s, o, n);
        let mut lo: usize = lo0;
        let mut hi: usize = if hi0 <= self.ancs.len() {
            hi0
        } else {
            self.ancs.len()
        };
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant hi <= self.ancs.len(),
                spec_anc_from(self, q, s@, o as int, n as int, lo as int, hi as int)
                    == spec_anc_find(self, id, s@, o as int, n as int),
            decreases hi - lo
        ))]
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let c = self.cmp_at(self.ancs[mid] as usize, q, s, o, n);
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

    /// Each key has at least 8 bytes, `fps[i]` is its fingerprint, and the
    /// entries are strictly increasing.
    pub fn keys_sorted(&self) -> bool {
        let n = self.has_data.len();
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            decreases n - i
        ))]
        while i < n {
            let (p, m) = self.key(i);
            if m < 8 {
                return false;
            }
            let f = fingerprint(&self.keys, p, m);
            if rd64_at(&self.fps, i) != f {
                return false;
            }
            if i > 0 {
                if self.cmp_at(i - 1, f, &self.keys, p, m) != 0 {
                    return false;
                }
            }
            i += 1;
        }
        true
    }

    /// The ancestor ids of every entry are strictly increasing ids.
    #[cfg_attr(verus_keep_ghost, verus_spec(requires self.has_data.len() < usize::MAX))]
    pub fn ancs_sorted(&self) -> bool {
        let n = self.has_data.len();
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant n == self.has_data.len(), n < usize::MAX,
            decreases n - i
        ))]
        while i < n {
            let lo = rd_at(&self.anc_start, i) as usize;
            let hi = rd_at(&self.anc_start, i + 1) as usize;
            if !run_sorted(&self.ancs, lo, hi, n) {
                return false;
            }
            i += 1;
        }
        true
    }

    /// The invariant of the index: `n < u32::MAX` entries; `fps`, `attrs` and
    /// `tags` have `n` elements; `starts` and `anc_start` have `n + 1`, are
    /// non-decreasing and end within `keys` and `ancs`; `fps[i]` is the
    /// fingerprint of key `i`, which has at least 8 bytes; the entries are
    /// strictly increasing in the key order; the ancestor ids of each entry
    /// are strictly increasing and below `n`.
    pub fn check(&self) -> bool {
        let n = self.has_data.len();
        if n >= u32::MAX as usize {
            return false;
        }
        if self.attrs.len() != n || self.tags.len() != n || self.fps.len() != n {
            return false;
        }
        if !runs_ok(&self.starts, n, self.keys.len()) {
            return false;
        }
        if !runs_ok(&self.anc_start, n, self.ancs.len()) {
            return false;
        }
        if !self.keys_sorted() {
            return false;
        }
        self.ancs_sorted()
    }
}

impl Entities for SortedIndex {
    // `?` on `Option` is not in the subset Aeneas translates here.
    #[allow(clippy::question_mark)]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == spec_entity(self, s@, o as int, n as int)
    ))]
    #[inline]
    fn entity(&self, _a: u32, s: &Vec<u8>, o: usize, n: usize) -> Option<u32> {
        let i = match self.find(s, o, n) {
            Some(i) => i,
            None => return None,
        };
        if flag_at(&self.has_data, i as usize) {
            Some(i)
        } else {
            None
        }
    }

    #[inline]
    fn attrs(&self, id: u32) -> u32 {
        rd_at(&self.attrs, id as usize)
    }

    #[inline]
    fn tags(&self, id: u32) -> u32 {
        rd_at(&self.tags, id as usize)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == spec_anc_find(self, id, s@, o as int, n as int)
    ))]
    #[inline]
    fn is_ancestor(&self, id: u32, s: &Vec<u8>, o: usize, n: usize) -> bool {
        self.anc_find(id, s, o, n)
    }

    /// More than `LARGE` entries: a search takes 8 steps or more.
    #[inline]
    fn large(&self) -> bool {
        self.has_data.len() > LARGE
    }
}

/// `e.entity(s, o, n)` for any instance.
fn entity_of<E: Entities>(e: &E, s: &Vec<u8>, o: usize, n: usize) -> Option<u32> {
    e.entity(0, s, o, n)
}

/// `entity_hint`, with the hint as given: Charon translates it from here
/// (`verif/scripts/extract.sh`).
pub fn index_entity_hint(
    ix: &SortedIndex,
    hint: u32,
    s: &Vec<u8>,
    o: usize,
    n: usize,
) -> Option<u32> {
    ix.entity_hint(hint, s, o, n)
}

/// `entity` through the [`Entities`] instance of [`SortedIndex`]. Charon
/// translates the whole instance from this use (`verif/scripts/extract.sh`
/// starts from here); `--start-from` does not take a trait impl path.
pub fn index_entity(ix: &SortedIndex, s: &Vec<u8>, o: usize, n: usize) -> Option<u32> {
    entity_of(ix, s, o, n)
}
