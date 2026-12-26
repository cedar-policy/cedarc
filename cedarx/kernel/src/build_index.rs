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

//! Building the [`SortedIndex`] of a store from its entities.
//!
//! [`build_index`] takes the entities as one [`KEntities`], which is not
//! trusted, and returns the index with one entry per distinct key, of an entity
//! or of a parent that is not an entity (no data); the ancestor run of an entity
//! is the transitive closure of its parents, sorted by id. A parent that is not
//! an entity has no parents.
//!
//! The steps: 1. `flat_keys`; 2. `first_items` (a hash table of the distinct
//! keys; two entities with the same key are an error); 3. `dedup` (sorts the
//! distinct keys; an id is a position); 4. `key_index`; 5. `closure` (the
//! ancestor runs); 6. the checks `SortedIndex::check`, `check_ents`, `check_ids`
//! and `check_parents`. The checks do not fail on an index built by steps 1–5;
//! they make the properties the proofs need facts of the run
//! (`CedarxProofs/IndexBuild.lean`) instead of properties of the hash table,
//! the sorts and the deduplication, which are not proved. A failed check is
//! [`IndexError::Invalid`].

use alloc::vec;
use alloc::vec::Vec;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::decode::push_bytes;
use crate::index::{SortedIndex, fingerprint, flag_at, rd_at, rd64_at, words_cmp};
use crate::mem::rd_u64;

/// Why [`build_index`] failed.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum IndexError {
    /// Two entities have the same key; the position in `entries` of the later
    /// one.
    DuplicateEntity(u32),
    /// `u32::MAX - 1` keys or more, or more than `u32::MAX` key bytes or
    /// ancestor ids.
    TooLarge,
    /// A key has fewer than 8 bytes (a UID key has at least 8).
    ShortKey,
    /// A check of the built index failed. Not expected: see the module
    /// documentation.
    Invalid,
}

/// No entity.
#[cfg_attr(verus_keep_ghost, verus_spec)]
const NONE: u32 = 0xFFFF_FFFF;

/// `u32::MAX` as a `usize`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
const U32MAX: usize = 0xFFFF_FFFF;

/// The keys of the items, concatenated in `buf`: item `t` is
/// `buf[off[t]..off[t+1]]`, of fingerprint `fp[t]`.
pub struct Keys {
    pub buf: Vec<u8>,
    pub off: Vec<u32>,
    pub fp: Vec<u64>,
}

/// The offset in `ks.buf` of item `t`.
#[inline(always)]
fn item_off(ks: &Keys, t: u32) -> usize {
    rd_at(&ks.off, t as usize) as usize
}

/// The length of item `t` (0 if its offsets decrease).
#[inline(always)]
fn item_len(ks: &Keys, t: u32) -> usize {
    let a = rd_at(&ks.off, t as usize) as usize;
    let b = rd_at(&ks.off, t as usize + 1) as usize;
    if a <= b { b - a } else { 0 }
}

/// `(offset, length)` in `ks.buf` of item `t`.
#[inline(always)]
fn item_range(ks: &Keys, t: u32) -> (usize, usize) {
    let i = t as usize;
    let a = rd_at(&ks.off, i) as usize;
    let b = rd_at(&ks.off, i + 1) as usize;
    (a, if a <= b { b - a } else { 0 })
}

/// Compare items `a` and `b` in the key order of the index: fingerprint,
/// length, 8-byte words. 0 if `a` is smaller, 1 if equal, 2 if greater, 3 if
/// a key has fewer than 8 bytes or is not in `ks.buf`.
pub fn item_cmp(ks: &Keys, a: u32, b: u32) -> u8 {
    let fa = rd64_at(&ks.fp, a as usize);
    let fb = rd64_at(&ks.fp, b as usize);
    if fa < fb {
        return 0;
    }
    if fa > fb {
        return 2;
    }
    let (oa, la) = item_range(ks, a);
    let (ob, lb) = item_range(ks, b);
    if la < lb {
        return 0;
    }
    if la > lb {
        return 2;
    }
    words_cmp(&ks.buf, oa, &ks.buf, ob, la)
}

/// Is `a` before `b`: by the keys of the items (`by_key`), or as numbers.
#[inline(always)]
fn before(ks: &Keys, by_key: bool, a: u32, b: u32) -> bool {
    if by_key {
        item_cmp(ks, a, b) == 0
    } else {
        a < b
    }
}

/// Sort `v` by `before` (bottom-up merge sort; stable).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.len() == v.len()
))]
pub fn merge_sort(v: Vec<u32>, ks: &Keys, by_key: bool) -> Vec<u32> {
    let n = v.len();
    let mut src = v;
    let mut w: usize = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant src.len() == n, 1 <= w,
        decreases n - w
    ))]
    while w < n {
        let mut dst: Vec<u32> = Vec::with_capacity(n);
        let mut lo: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant lo <= n, dst.len() == lo, src.len() == n, 1 <= w,
            decreases n - lo
        ))]
        while lo < n {
            let mid = if w < n - lo { lo + w } else { n };
            let hi = if w < n - mid { mid + w } else { n };
            let mut i = lo;
            let mut j = mid;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant lo <= i, i <= mid, mid <= j, j <= hi, hi <= n, src.len() == n,
                    dst.len() == lo + (i - lo) + (j - mid),
                decreases (mid - i) + (hi - j)
            ))]
            while i < mid || j < hi {
                let right = if i >= mid {
                    true
                } else if j >= hi {
                    false
                } else {
                    before(ks, by_key, src[j], src[i])
                };
                if right {
                    dst.push(src[j]);
                    j += 1;
                } else {
                    dst.push(src[i]);
                    i += 1;
                }
            }
            lo = hi;
        }
        src = dst;
        w = if w < n - w { w + w } else { n };
    }
    src
}

/// A hash of the key of item `t`: its length and full 8-byte words, then its
/// fingerprint (the last 8 bytes), mixed by multiplication.
fn item_hash(ks: &Keys, t: u32) -> u64 {
    let (o, m) = item_range(ks, t);
    let mut h: u64 = (m as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    if o > ks.buf.len() || m > ks.buf.len() - o {
        return h;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= m, o <= ks.buf.len(), m <= ks.buf.len() - o,
        decreases m - i
    ))]
    while 8 <= m - i {
        h = (h ^ rd_u64(&ks.buf, o + i)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        i += 8;
    }
    h = (h ^ rd64_at(&ks.fp, t as usize)).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    h ^ (h >> 32)
}

/// Sort the ancestor run `v` by id: insertion sort in place for a run of at
/// most 32 ids (most runs; no allocation), `merge_sort` otherwise.
pub fn sort_run(v: Vec<u32>, ks: &Keys) -> Vec<u32> {
    let n = v.len();
    if n > 32 {
        return merge_sort(v, ks, false);
    }
    let mut v = v;
    let mut i: usize = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant v.len() == n,
        decreases n - i
    ))]
    while i < n {
        let x = v[i];
        let mut j: usize = i;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant j <= i, i < n, v.len() == n,
            decreases j
        ))]
        while j > 0 && v[j - 1] > x {
            v[j] = v[j - 1];
            j -= 1;
        }
        v[j] = x;
        i += 1;
    }
    v
}

/// Step 2: `first[t]`, the first item with the key of item `t` (`t` itself if
/// none before it), by a hash table of item numbers with `2 * n + 1` slots
/// and linear probing; keys are compared with `item_cmp`. A table with no free
/// slot is not expected (it has more slots than items); `t` is then its own
/// first item, and the checks of `build_index` fail on the repeated key.
pub fn first_items(ks: &Keys) -> Vec<u32> {
    let n = ks.fp.len();
    let mut first: Vec<u32> = Vec::with_capacity(n);
    if n >= U32MAX {
        return first;
    }
    let cap: usize = n + n + 1;
    let mut table: Vec<u32> = vec![NONE; cap];
    let mut t: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant t <= n, n == ks.fp.len(), n < U32MAX, cap == n + n + 1, table.len() == cap,
        decreases n - t
    ))]
    while t < n {
        let mut slot = (item_hash(ks, t as u32) % (cap as u64)) as usize;
        let mut f = t as u32;
        let mut fuel = cap;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant table.len() == cap, slot < cap, t < n, n < U32MAX,
            decreases fuel
        ))]
        while fuel > 0 {
            fuel -= 1;
            let e = table[slot];
            if e == NONE {
                table[slot] = t as u32;
                fuel = 0;
            } else if item_cmp(ks, e, t as u32) == 1 {
                f = e;
                fuel = 0;
            } else {
                slot = if slot + 1 < cap { slot + 1 } else { 0 };
            }
        }
        first.push(f);
        t += 1;
    }
    first
}

/// `v[i] = x`, or nothing out of range.
#[inline(always)]
fn set_at(v: &mut Vec<u32>, i: usize, x: u32) {
    if i < v.len() {
        v[i] = x;
    }
}

/// `(item_id, rep, ent)`, the result of [`dedup`].
pub type Dedup = (Vec<u32>, Vec<u32>, Vec<u32>);

/// Step 3: `(item_id, rep, ent)`: the id of each item, and for each id, its
/// first item and its entity (`NONE` if none). The ids are the positions of
/// the distinct keys (the items `t` with `first[t] = t`) sorted by key. The
/// entities are the first items, so an entity whose key is that of an earlier
/// item is a duplicate entity.
pub fn dedup(ks: &Keys, first: &Vec<u32>, ne: usize) -> Result<Dedup, IndexError> {
    let ni = first.len();
    let mut reps: Vec<u32> = Vec::new();
    let mut t: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant t <= ni, ni == first.len(),
        decreases ni - t
    ))]
    while t < ni {
        let f = first[t] as usize;
        if f == t {
            reps.push(t as u32);
        } else if t < ne {
            return Err(IndexError::DuplicateEntity(t as u32));
        }
        t += 1;
    }
    let rep = merge_sort(reps, ks, true);
    let nr = rep.len();
    // `pos[t]`: the id of the distinct key `t`.
    let mut pos: Vec<u32> = vec![0u32; ni];
    let mut ent: Vec<u32> = Vec::with_capacity(nr);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= nr, nr == rep.len(),
        decreases nr - i
    ))]
    while i < nr {
        let r = rep[i];
        set_at(&mut pos, r as usize, i as u32);
        ent.push(if (r as usize) < ne { r } else { NONE });
        i += 1;
    }
    let mut item_id: Vec<u32> = Vec::with_capacity(ni);
    t = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant t <= ni, ni == first.len(),
        decreases ni - t
    ))]
    while t < ni {
        item_id.push(rd_at(&pos, first[t] as usize));
        t += 1;
    }
    Ok((item_id, rep, ent))
}

/// Mark the ids of the parents of entity `e` (`item_id[pst[e]..pst[e+1]]`) that
/// `me` has not marked, and push them on `stack` and `anc`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires e < usize::MAX,
    ensures final(mark).len() == old(mark).len()
))]
fn visit_parents(
    mark: &mut Vec<u32>,
    stack: &mut Vec<u32>,
    anc: &mut Vec<u32>,
    item_id: &Vec<u32>,
    pst: &Vec<u32>,
    e: usize,
    me: u32,
) {
    let lo = rd_at(pst, e) as usize;
    let hi = rd_at(pst, e + 1) as usize;
    let mut t = lo;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant mark.len() == old(mark).len(),
        decreases hi - t
    ))]
    while t < hi {
        let q = rd_at(item_id, t) as usize;
        if q < mark.len() {
            if mark[q] != me {
                mark[q] = me;
                anc.push(q as u32);
                stack.push(q as u32);
            }
        }
        t += 1;
    }
}

/// The search from entity `e` for the id `me`: mark the ids of its parents,
/// then pop an id from `stack` and mark the ids of the parents of its entity,
/// until `stack` is empty. Every id is marked (and pushed on `stack` and `anc`)
/// at most once: at most `mark.len()` pops. Is `stack` empty at the end?
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires e < usize::MAX,
    ensures final(mark).len() == old(mark).len()
))]
fn search(
    mark: &mut Vec<u32>,
    stack: &mut Vec<u32>,
    anc: &mut Vec<u32>,
    ent: &Vec<u32>,
    item_id: &Vec<u32>,
    pst: &Vec<u32>,
    ne: usize,
    e: usize,
    me: u32,
) -> bool {
    stack.clear();
    visit_parents(mark, stack, anc, item_id, pst, e, me);
    let mut fuel = mark.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant mark.len() == old(mark).len(),
        decreases fuel
    ))]
    while stack.len() > 0 && fuel > 0 {
        fuel -= 1;
        let top = stack.len() - 1;
        let p = stack[top];
        stack.truncate(top);
        let f = rd_at(ent, p as usize) as usize;
        if f < ne {
            visit_parents(mark, stack, anc, item_id, pst, f, me);
        }
    }
    stack.len() == 0
}

/// Append `run` to `ancs` while its ids are below `mark.len()` and marked by
/// `me`. Are they all?
fn append_run(ancs: &mut Vec<u32>, run: &Vec<u32>, mark: &Vec<u32>, me: u32) -> bool {
    let m = run.len();
    let mut ok = true;
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= m, m == run.len(),
        decreases m - j
    ))]
    while j < m && ok {
        let x = run[j];
        if (x as usize) < mark.len() && mark[x as usize] == me {
            ancs.push(x);
        } else {
            ok = false;
        }
        j += 1;
    }
    ok
}

/// Step 5: `(anc_start, ancs)`, the ancestor runs of the ids `0..n` (`n =
/// ent.len()`): for an entity, the ids reached from its parents through the
/// parents of the entities, sorted; empty for an id without an entity. Every id
/// of a run is checked to be below `n` and marked by its entity.
pub fn closure(
    ent: &Vec<u32>,
    item_id: &Vec<u32>,
    pst: &Vec<u32>,
    ne: usize,
    ks: &Keys,
) -> Result<(Vec<u32>, Vec<u32>), IndexError> {
    let n = ent.len();
    if n >= U32MAX {
        return Err(IndexError::TooLarge);
    }
    let mut anc_start: Vec<u32> = Vec::with_capacity(n + 1);
    let mut ancs: Vec<u32> = Vec::new();
    let mut mark: Vec<u32> = vec![NONE; n];
    let mut stack: Vec<u32> = Vec::new();
    let mut ok = true;
    let mut big = false;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, n == ent.len(), n < U32MAX, mark.len() == n,
        decreases n - i
    ))]
    while i < n && ok && !big {
        if ancs.len() > U32MAX {
            big = true;
        } else {
            anc_start.push(ancs.len() as u32);
            let e = ent[i] as usize;
            if e < ne {
                let me = i as u32;
                let mut anc: Vec<u32> = Vec::new();
                if search(
                    &mut mark, &mut stack, &mut anc, ent, item_id, pst, ne, e, me,
                ) {
                    let run = sort_run(anc, ks);
                    ok = append_run(&mut ancs, &run, &mark, me);
                } else {
                    ok = false;
                }
            }
        }
        i += 1;
    }
    if big || ancs.len() > U32MAX {
        return Err(IndexError::TooLarge);
    }
    if !ok {
        return Err(IndexError::Invalid);
    }
    anc_start.push(ancs.len() as u32);
    Ok((anc_start, ancs))
}

/// The entities of a store in one buffer, as [`build_index`] takes them:
/// the key bytes of the items, concatenated in `buf` (item `t` is
/// `buf[off[t]..off[t+1]]`), the `ne` entities first; the parents of entity
/// `k` are the items `pst[k]..pst[k+1]`; `attrs[k]` and `tags[k]` are the
/// addresses of its attribute and tag records. Nothing about it is trusted:
/// the checks of [`build_index`] relate the index to it.
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, PartialEq, Eq))]
pub struct KEntities {
    pub buf: Vec<u8>,
    pub off: Vec<u32>,
    pub pst: Vec<u32>,
    pub attrs: Vec<u32>,
    pub tags: Vec<u32>,
}

/// Step 1: the items of `buf` and `off` with their
/// fingerprints. Every key has at least 8 bytes, the offsets are
/// non-decreasing and within `buf`, and there are fewer than `u32::MAX - 1`
/// items.
pub fn flat_keys(buf: Vec<u8>, off: Vec<u32>) -> Result<Keys, IndexError> {
    let ni = if off.len() > 0 { off.len() - 1 } else { 0 };
    if off.len() == 0 || ni >= U32MAX - 1 || buf.len() > U32MAX {
        return Err(IndexError::TooLarge);
    }
    let r = items_ok(&buf, &off, ni);
    if r == 1 {
        return Err(IndexError::ShortKey);
    }
    if r != 0 {
        return Err(IndexError::Invalid);
    }
    let fp = item_fps(&buf, &off, ni);
    Ok(Keys { buf, off, fp })
}

/// 0 if each of the `ni` items is in `buf` with at least 8 bytes, 1 if an
/// item in `buf` has fewer, 2 if an item is not in `buf`.
pub(crate) fn items_ok(buf: &Vec<u8>, off: &Vec<u32>, ni: usize) -> u8 {
    let mut r: u8 = 0;
    let mut t: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant t <= ni,
        decreases ni - t
    ))]
    while t < ni && r == 0 {
        let a = rd_at(off, t) as usize;
        let b = rd_at(off, t + 1) as usize;
        if b < a || b > buf.len() {
            r = 2;
        } else if b - a < 8 {
            r = 1;
        }
        t += 1;
    }
    r
}

/// The fingerprints of the `ni` items.
fn item_fps(buf: &Vec<u8>, off: &Vec<u32>, ni: usize) -> Vec<u64> {
    let mut fp: Vec<u64> = Vec::with_capacity(ni);
    let mut t: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant t <= ni,
        decreases ni - t
    ))]
    while t < ni {
        let a = rd_at(off, t) as usize;
        let b = rd_at(off, t + 1) as usize;
        fp.push(if a <= b {
            fingerprint(buf, a, b - a)
        } else {
            0
        });
        t += 1;
    }
    fp
}

/// Step 4: the index of the keys `rep` (item numbers) with the data of the
/// entities `ent` (`attrs[e]`, `tags[e]` for entity `e`), without ancestors.
pub fn key_index(
    attrs: &Vec<u32>,
    tags: &Vec<u32>,
    ks: &Keys,
    rep: &Vec<u32>,
    ent: &Vec<u32>,
) -> Result<SortedIndex, IndexError> {
    let ne = attrs.len();
    let n = rep.len();
    if n >= U32MAX {
        return Err(IndexError::TooLarge);
    }
    let mut ix = SortedIndex {
        keys: Vec::with_capacity(ks.buf.len()),
        starts: Vec::with_capacity(n + 1),
        fps: Vec::with_capacity(n),
        has_data: Vec::with_capacity(n),
        attrs: Vec::with_capacity(n),
        tags: Vec::with_capacity(n),
        anc_start: Vec::new(),
        ancs: Vec::new(),
    };
    let mut i: usize = 0;
    let mut big = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, n == rep.len(), ne == attrs.len(),
        decreases n - i
    ))]
    while i < n && !big {
        if ix.keys.len() > U32MAX {
            big = true;
        } else {
            let t = rep[i];
            let (o, m) = item_range(ks, t);
            ix.starts.push(ix.keys.len() as u32);
            push_bytes(&mut ix.keys, &ks.buf, o, m);
            ix.fps.push(rd64_at(&ks.fp, t as usize));
            let e = rd_at(ent, i) as usize;
            if e < ne {
                ix.has_data.push(true);
                ix.attrs.push(attrs[e]);
                ix.tags.push(rd_at(tags, e));
            } else {
                ix.has_data.push(false);
                ix.attrs.push(0);
                ix.tags.push(0);
            }
        }
        i += 1;
    }
    if big || ix.keys.len() > U32MAX {
        return Err(IndexError::TooLarge);
    }
    ix.starts.push(ix.keys.len() as u32);
    Ok(ix)
}

/// Entry `i` of `ix` has data, the key of item `e` of `ks` (at least 8
/// bytes), and the attributes `a` and tags `g`.
fn ent_ok(ix: &SortedIndex, i: usize, ks: &Keys, e: u32, a: u32, g: u32) -> bool {
    let o = item_off(ks, e);
    let m = item_len(ks, e);
    m >= 8
        && i < usize::MAX
        && o <= ks.buf.len()
        && m <= ks.buf.len() - o
        && ix.cmp_at(i, fingerprint(&ks.buf, o, m), &ks.buf, o, m) == 1
        && flag_at(&ix.has_data, i)
        && rd_at(&ix.attrs, i) == a
        && rd_at(&ix.tags, i) == g
}

/// Entry `i` of `ix` has no data.
fn no_data(ix: &SortedIndex, i: usize) -> bool {
    !flag_at(&ix.has_data, i)
}

/// Entity `k` is the entity of the entry `item_id[k]`, for every `k < ne`.
pub fn check_ids(ix: &SortedIndex, ent: &Vec<u32>, item_id: &Vec<u32>, ne: usize) -> bool {
    let n = ix.has_data.len();
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        decreases ne - k
    ))]
    while k < ne {
        let i = rd_at(item_id, k) as usize;
        if i >= n || rd_at(ent, i) as usize != k {
            return false;
        }
        k += 1;
    }
    true
}

/// Every entry `i` with `ent[i] = e` an entity has the key of item `e` and
/// the data `attrs[e]`, `tags[e]`; every other entry has no data. `ent` has
/// one element per entry.
pub fn check_ents(
    ix: &SortedIndex,
    ent: &Vec<u32>,
    ks: &Keys,
    attrs: &Vec<u32>,
    tags: &Vec<u32>,
) -> bool {
    let n = ix.has_data.len();
    let ne = attrs.len();
    if ent.len() != n || tags.len() != ne {
        return false;
    }
    let mut ok = true;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, n == ent.len(), ne == attrs.len(), ne == tags.len(),
        decreases n - i
    ))]
    while i < n && ok {
        let e = ent[i] as usize;
        if e < ne {
            ok = ent_ok(ix, i, ks, e as u32, attrs[e], tags[e]);
        } else {
            ok = no_data(ix, i);
        }
        i += 1;
    }
    ok
}

/// Item `t` (a parent of an entity whose entry is `id`) has a key of at
/// least 8 bytes in `ks.buf`, it is the key of the entry `item_id[t]`, and it
/// is in the ancestor run of `id`.
fn par_ok(ix: &SortedIndex, ks: &Keys, item_id: &Vec<u32>, t: u32, id: u32) -> bool {
    let n = ix.has_data.len();
    let o = item_off(ks, t);
    let m = item_len(ks, t);
    let q = rd_at(item_id, t as usize) as usize;
    m >= 8
        && o <= ks.buf.len()
        && m <= ks.buf.len() - o
        && q < n
        && ix.cmp_at(q, fingerprint(&ks.buf, o, m), &ks.buf, o, m) == 1
        && ix.anc_find(id, &ks.buf, o, m)
}

/// Every item `t` in `lo..hi` is as `par_ok` states.
fn parents_ok(
    ix: &SortedIndex,
    ks: &Keys,
    item_id: &Vec<u32>,
    lo: usize,
    hi: usize,
    id: u32,
) -> bool {
    if hi > U32MAX {
        return false;
    }
    let mut ok = true;
    let mut t: usize = lo;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant hi <= U32MAX,
        decreases hi - t
    ))]
    while t < hi && ok {
        ok = par_ok(ix, ks, item_id, t as u32, id);
        t += 1;
    }
    ok
}

/// For every entity `k`: its parents, the items `pst[k]..pst[k+1]`, are as
/// `parents_ok` states, with `id = item_id[k]`.
pub fn check_parents(
    ix: &SortedIndex,
    ks: &Keys,
    item_id: &Vec<u32>,
    pst: &Vec<u32>,
    ne: usize,
) -> bool {
    if pst.len() == 0 || pst.len() - 1 != ne {
        return false;
    }
    let mut ok = true;
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant k <= ne, pst.len() == ne + 1,
        decreases ne - k
    ))]
    while k < ne && ok {
        ok = parents_ok(
            ix,
            ks,
            item_id,
            pst[k] as usize,
            pst[k + 1] as usize,
            rd_at(item_id, k),
        );
        k += 1;
    }
    ok
}

/// The index of the entities `fe`. See the module documentation.
pub fn build_index(fe: KEntities) -> Result<SortedIndex, IndexError> {
    let KEntities {
        buf,
        off,
        pst,
        attrs,
        tags,
    } = fe;
    let ne = attrs.len();
    let ks = flat_keys(buf, off)?;
    if ne > ks.fp.len() {
        return Err(IndexError::Invalid);
    }
    let first = first_items(&ks);
    let (item_id, rep, ent) = dedup(&ks, &first, ne)?;
    let mut ix = key_index(&attrs, &tags, &ks, &rep, &ent)?;
    let (anc_start, ancs) = closure(&ent, &item_id, &pst, ne, &ks)?;
    ix.anc_start = anc_start;
    ix.ancs = ancs;
    if !ix.check() {
        return Err(IndexError::Invalid);
    }
    if !check_ents(&ix, &ent, &ks, &attrs, &tags) {
        return Err(IndexError::Invalid);
    }
    if !check_ids(&ix, &ent, &item_id, ne) {
        return Err(IndexError::Invalid);
    }
    if !check_parents(&ix, &ks, &item_id, &pst, ne) {
        return Err(IndexError::Invalid);
    }
    Ok(ix)
}

#[cfg(test)]
mod tests {
    extern crate std;

    use super::*;
    use crate::exec::Entities;
    use alloc::collections::BTreeSet;

    /// A 12-byte key; keys `a` and `b` share their fingerprint when
    /// `a % 7 == b % 7`, so the sort and the lookups compare the words.
    fn key(a: u32) -> Vec<u8> {
        let mut k = Vec::new();
        k.extend_from_slice(&(a / 7).to_le_bytes());
        k.extend_from_slice(&(a % 7).to_le_bytes());
        k.extend_from_slice(&0u32.to_le_bytes());
        k
    }

    /// An entity: its number, and the numbers of its parents.
    type Ent = (u32, std::vec::Vec<u32>);

    fn ent(a: u32, parents: &[u32]) -> Ent {
        (a, parents.to_vec())
    }

    /// The `KEntities` of `es`: entity `a` has the attributes `100 + a` and
    /// the tags `200 + a`.
    fn flat(es: &[Ent]) -> KEntities {
        let mut keys: std::vec::Vec<std::vec::Vec<u8>> = es.iter().map(|e| key(e.0)).collect();
        let mut pst = Vec::new();
        for e in es {
            pst.push(keys.len() as u32);
            keys.extend(e.1.iter().map(|&p| key(p)));
        }
        pst.push(keys.len() as u32);
        let mut buf = Vec::new();
        let mut off = alloc::vec![0u32];
        for k in &keys {
            buf.extend_from_slice(k);
            off.push(buf.len() as u32);
        }
        KEntities {
            buf,
            off,
            pst,
            attrs: es.iter().map(|e| 100 + e.0).collect(),
            tags: es.iter().map(|e| 200 + e.0).collect(),
        }
    }

    /// Lookups and ancestor runs agree with a direct closure, on a graph with
    /// cycles and parents that are not entities, for sizes around powers of 2
    /// (the merge passes).
    #[test]
    fn closure_and_lookups() {
        for n in [0u32, 1, 2, 3, 7, 8, 9, 31, 64, 100] {
            // Entities: the even numbers below 2n, in decreasing order; the
            // parents of `a`: `(3a + 1) % 2n` and `(5a + 2) % 2n`.
            let m = 2 * n.max(1);
            let ids: std::vec::Vec<u32> = (0..n).rev().map(|i| 2 * i).collect();
            let pars = |a: u32| [(3 * a + 1) % m, (5 * a + 2) % m];
            let es: std::vec::Vec<Ent> = ids.iter().map(|&a| ent(a, &pars(a))).collect();
            let ix = build_index(flat(&es)).unwrap();
            assert!(ix.check());
            let is_ent: BTreeSet<u32> = ids.iter().copied().collect();
            for &a in &ids {
                let k = key(a);
                let id = ix.entity(0, &k, 0, k.len()).expect("entity");
                assert_eq!(ix.attrs(id), 100 + a);
                assert_eq!(ix.tags(id), 200 + a);
                let mut seen = BTreeSet::new();
                let mut stack: std::vec::Vec<u32> = pars(a).to_vec();
                while let Some(p) = stack.pop() {
                    if seen.insert(p) && is_ent.contains(&p) {
                        stack.extend(pars(p));
                    }
                }
                for b in 0..m + 3 {
                    let kb = key(b);
                    assert_eq!(ix.is_ancestor(id, &kb, 0, kb.len()), seen.contains(&b));
                }
            }
            for b in 0..m + 3 {
                let kb = key(b);
                assert_eq!(
                    ix.entity(0, &kb, 0, kb.len()).is_some(),
                    is_ent.contains(&b)
                );
            }
        }
    }

    /// A chain `a -> a-1 -> … -> 0` of 200 entities, each also listing 0 and
    /// the non-entity 999 as parents: ancestor runs of every length up to 200
    /// (insertion sort up to 32 ids, merge sort above), and keys listed by
    /// every entity (one hash table entry each).
    #[test]
    fn chain() {
        let n = 200u32;
        let es: std::vec::Vec<Ent> = (0..n)
            .rev()
            .map(|a| {
                if a == 0 {
                    ent(0, &[999])
                } else {
                    ent(a, &[a - 1, 0, 999])
                }
            })
            .collect();
        let ix = build_index(flat(&es)).unwrap();
        assert_eq!(ix.has_data.len(), n as usize + 1);
        for a in 0..n {
            let k = key(a);
            let id = ix.entity(0, &k, 0, k.len()).expect("entity");
            for b in 0..n + 2 {
                let kb = key(b);
                assert_eq!(ix.is_ancestor(id, &kb, 0, kb.len()), b < a, "{a} {b}");
            }
            let k999 = key(999);
            assert!(ix.is_ancestor(id, &k999, 0, k999.len()));
        }
    }

    /// `build_index` does not panic on arbitrary inputs, and every index it
    /// returns passes `check` (xorshift64*, fixed seeds).
    #[test]
    fn arbitrary_inputs() {
        let mut x: u64 = 0x9E37_79B9_7F4A_7C15;
        let mut next = |n: u32| -> u32 {
            x ^= x >> 12;
            x ^= x << 25;
            x ^= x >> 27;
            ((x.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 33) % (n as u64)) as u32
        };
        for _ in 0..2000 {
            let es: std::vec::Vec<Ent> = (0..next(6))
                .map(|_| {
                    let a = next(12);
                    let ps: std::vec::Vec<u32> = (0..next(4)).map(|_| next(12)).collect();
                    (a, ps)
                })
                .collect();
            let mut fe = flat(&es);
            // Corrupt one field, or none.
            match next(6) {
                0 if !fe.off.is_empty() => {
                    let i = next(fe.off.len() as u32) as usize;
                    fe.off[i] = next(fe.buf.len() as u32 + 20);
                }
                1 if !fe.pst.is_empty() => {
                    let i = next(fe.pst.len() as u32) as usize;
                    fe.pst[i] = next(fe.off.len() as u32 + 3);
                }
                2 => {
                    fe.attrs.push(7);
                }
                3 if !fe.buf.is_empty() => {
                    let i = next(fe.buf.len() as u32) as usize;
                    fe.buf[i] ^= 1;
                }
                _ => {}
            }
            if let Ok(ix) = build_index(fe) {
                assert!(ix.check());
            }
        }
    }

    #[test]
    fn errors() {
        let es = [ent(3, &[]), ent(4, &[3]), ent(3, &[4])];
        assert_eq!(
            build_index(flat(&es)).err(),
            Some(IndexError::DuplicateEntity(2))
        );
        let mut short = flat(&[ent(5, &[6])]);
        short.buf.truncate(12 + 3);
        short.off[2] = 15;
        assert_eq!(build_index(short).err(), Some(IndexError::ShortKey));
        // A parent that is also an entity is not a duplicate.
        assert!(build_index(flat(&[ent(1, &[2]), ent(2, &[1])])).is_ok());
        // Inputs that do not fit together are rejected or give a checked
        // index, never a panic.
        let mut bad = flat(&[ent(1, &[2]), ent(2, &[1])]);
        bad.off[1] = 100;
        assert!(build_index(bad).is_err());
        let mut bad = flat(&[ent(1, &[2]), ent(2, &[1])]);
        bad.pst[1] = 0;
        let _ = build_index(bad);
        let mut bad = flat(&[ent(1, &[2]), ent(2, &[1])]);
        bad.tags.pop();
        assert!(build_index(bad).is_err());
    }
}
