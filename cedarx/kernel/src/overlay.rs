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

//! An entity overlay: a few entities added to a shared base index for one request.
//!
//! [`Overlay`] holds the added entities in the layout of a [`SortedIndex`] that is not sorted: entries
//! `0..k` are the added entities, followed by one entry per ancestor occurrence that only stores the
//! bytes of the ancestor's key. An entity id of the overlay is `nbase + j`, where `nbase` is the
//! number of entries of the base index and `j` the entry. [`Overlaid`] answers the [`Entities`]
//! queries from the overlay for these ids and from the base for the others.
//!
//! [`prepare_overlay`] builds an [`Overlay`] from the direct parent lists of the added entities. It
//! checks them against the rules of `docs/ENTITY_OVERLAY_DESIGN.md` §4.5, computes the closed
//! ancestor lists (the added entities' own parents, the ancestors of base parents, and the ancestors
//! reached through other added entities), and fills the overlay. [`check_overlay`] runs the schema
//! check on the added entities only.
//!
//! The attribute and tag records of the added entities are not in this crate's data: `fe.attrs` and
//! `fe.tags` hold their addresses, which the caller packed into the request segment.

use alloc::vec::Vec;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::build_index::{KEntities, items_ok};
use crate::exec::Entities;
use crate::index::{SortedIndex, fingerprint, flag_at, key_cmp, rd_at};
use crate::mem::rd_u8;
use crate::schema::{KSchema, check_entity};

/// The most entities one overlay holds.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const OVERLAY_MAX: usize = 16;

/// The most direct parent entries (duplicates counted) of one added entity.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const OVERLAY_MAX_PARENTS: usize = 16;

/// The most distinct closed ancestors of one added entity.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub const OVERLAY_MAX_ANCS: usize = 64;

/// `u32::MAX` as a `usize`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
const U32MAX: usize = 0xFFFF_FFFF;

/// The added entities of one request, in the layout of the module documentation.
#[derive(Clone)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, Default, PartialEq, Eq))]
pub struct Overlay {
    /// The number of entries of the base index: the id of added entity `j` is `nbase + j`.
    pub nbase: u32,
    /// The number of added entities. `ix.has_data[i]` holds for `i < k` and for no other `i`.
    pub k: u32,
    /// The entries. Not sorted, and `ix.check()` does not hold of it.
    pub ix: SortedIndex,
}

/// Why [`prepare_overlay`] refused its input. The `u32` is the position of the entity in the added
/// list.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum OverlayError {
    /// `fe` is not a well-shaped [`KEntities`], or a key to copy has fewer than 8 bytes. Not one of
    /// the rules.
    Malformed,
    /// Rule 1: more than [`OVERLAY_MAX`] entities.
    TooMany,
    /// Rule 2: a key of fewer than 8 bytes.
    ShortKey(u32),
    /// Rule 3: the key of an earlier added entity.
    DuplicateAdded(u32),
    /// Rule 4: more than [`OVERLAY_MAX_PARENTS`] parent entries.
    TooManyParents(u32),
    /// Rule 5: the key is an entity of the base.
    InBase(u32),
    /// Rule 6: the base names the key only as a parent, and the entity has a parent.
    NamedByBase(u32),
    /// Rule 7: more than [`OVERLAY_MAX_ANCS`] distinct closed ancestors.
    TooManyAncestors(u32),
    /// Rule 8: an id or an offset would not fit in a `u32`.
    TooLarge,
    /// Rule 9: a direct parent of the entity is the key of an added entity (itself included).
    ParentIsAdded(u32),
}

#[cfg(verus_keep_ghost)]
verus! {
/// The first `j' >= j` below `ov.k` whose key is `s[o..o+n]`, comparing as `SortedIndex::cmp_at`.
pub open spec fn spec_ov_find_from(
    ov: &Overlay, q: u64, s: Seq<u8>, o: int, n: int, j: int,
) -> Option<u32>
    decreases ov.k - j,
{
    if j < 0 || j >= ov.k as int {
        None
    } else if crate::index::spec_cmp_at(&ov.ix, j, q, s, o, n) == 1 {
        Some(j as u32)
    } else {
        spec_ov_find_from(ov, q, s, o, n, j + 1)
    }
}

/// Entry `i` of `ix` has a key of at least 8 bytes, and `fps[i]` is its fingerprint.
pub open spec fn key_entry_ok(ix: &SortedIndex, i: int) -> bool {
    &&& ix.starts@[i] <= ix.starts@[i + 1]
    &&& ix.starts@[i + 1] - ix.starts@[i] >= 8
    &&& ix.fps@[i] == crate::index::spec_fingerprint(
        ix.keys@, ix.starts@[i] as int, (ix.starts@[i + 1] - ix.starts@[i]) as int)
}

/// `ix` has `m` entries of key bytes: `starts` and `fps` for them, ending at `keys.len()`, each
/// entry with `key_entry_ok`.
pub open spec fn keys_ok(ix: &SortedIndex, m: int) -> bool {
    &&& ix.starts@.len() == m + 1
    &&& ix.fps@.len() == m
    &&& ix.starts@[m] == ix.keys@.len()
    &&& forall|i: int| #![trigger ix.starts@[i]] 0 <= i <= m ==> ix.starts@[i] <= ix.starts@[m]
    &&& forall|i: int| 0 <= i < m ==> #[trigger] key_entry_ok(ix, i)
}

/// The ancestor runs of an index of `m` entries: `anc_start` non-decreasing and ending within
/// `ancs`, the ancestor ids below `m`, strictly increasing within a run.
pub open spec fn anc_ok(ix: &SortedIndex, m: int) -> bool {
    &&& ix.anc_start@.len() == m + 1
    &&& ix.anc_start@[m] <= ix.ancs@.len()
    &&& forall|i: int| #![trigger ix.anc_start@[i]] 0 <= i < m ==>
        ix.anc_start@[i] <= ix.anc_start@[i + 1]
    &&& forall|t: int| #![trigger ix.ancs@[t]] 0 <= t < ix.ancs@.len() ==> ix.ancs@[t] < m
    &&& forall|i: int, t: int| #![trigger ix.anc_start@[i], ix.ancs@[t]]
        0 <= i < m && ix.anc_start@[i] <= t && t + 1 < ix.anc_start@[i + 1] ==>
        ix.ancs@[t] < ix.ancs@[t + 1]
}

/// What `prepare_overlay` guarantees of the overlay it returns: with `m` entries, `k <= 16` added
/// entities (the entries `0..k`, the only ones with data), `nbase + k < u32::MAX`; `keys_ok`;
/// `anc_ok`.
pub open spec fn ov_wf(ov: &Overlay) -> bool {
    let m = ov.ix.has_data@.len() as int;
    &&& (ov.k as int) <= (OVERLAY_MAX as int)
    &&& (ov.k as int) <= m
    &&& (ov.nbase as int) + (ov.k as int) < (u32::MAX as int)
    &&& m < (u32::MAX as int)
    &&& keys_ok(&ov.ix, m)
    &&& ov.ix.attrs@.len() == m
    &&& ov.ix.tags@.len() == m
    &&& anc_ok(&ov.ix, m)
    &&& forall|i: int| #![trigger ov.ix.has_data@[i]] 0 <= i < m ==>
        (ov.ix.has_data@[i] <==> i < (ov.k as int))
}

/// The entries `0..ne` are added entities and the entries `ne..ne+T` are ancestor occurrences:
/// `keys_ok`, one `has_data`, `attrs` and `tags` slot per entry, data only for the added entities,
/// and `ancs` holds the ids `ne, ne + 1, ...` of the occurrences.
pub open spec fn ent_inv(ix: &SortedIndex, ne: int, t: int) -> bool {
    &&& keys_ok(ix, ne + t)
    &&& ix.has_data@.len() == ne + t
    &&& ix.attrs@.len() == ne + t
    &&& ix.tags@.len() == ne + t
    &&& forall|x: int| #![trigger ix.has_data@[x]] 0 <= x < ne + t ==> (ix.has_data@[x] <==> x < ne)
    &&& ix.ancs@.len() == t
    &&& forall|x: int| #![trigger ix.ancs@[x]] 0 <= x < t ==> ix.ancs@[x] == ne + x
}

/// `j` run starts are in `anc_start`, non-decreasing and at most `t`.
pub open spec fn run_inv(ix: &SortedIndex, j: int, t: int) -> bool {
    &&& ix.anc_start@.len() == j
    &&& forall|x: int| #![trigger ix.anc_start@[x]] 0 <= x < j ==> ix.anc_start@[x] <= t
    &&& forall|x: int| #![trigger ix.anc_start@[x]] 0 <= x && x + 1 < j ==>
        ix.anc_start@[x] <= ix.anc_start@[x + 1]
}

/// `run_inv` for `ne` runs, followed by `x` copies of `t`.
pub open spec fn tail_inv(ix: &SortedIndex, ne: int, t: int, x: int) -> bool {
    &&& ix.anc_start@.len() == ne + x
    &&& forall|y: int| #![trigger ix.anc_start@[y]] 0 <= y < ne ==> ix.anc_start@[y] <= t
    &&& forall|y: int| #![trigger ix.anc_start@[y]] ne <= y < ne + x ==> ix.anc_start@[y] == t
    &&& forall|y: int| #![trigger ix.anc_start@[y]] 0 <= y && y + 1 < ne + x ==>
        ix.anc_start@[y] <= ix.anc_start@[y + 1]
}

/// The bytes of a key that `s2` extends from `s1` have the same fingerprint.
pub proof fn lemma_fp_prefix(s1: Seq<u8>, s2: Seq<u8>, o: int, n: int)
    requires
        0 <= o, n >= 8, o + n <= s1.len(), s1.len() <= s2.len(),
        forall|i: int| 0 <= i < s1.len() ==> s2[i] == s1[i],
    ensures
        crate::index::spec_fingerprint(s2, o, n) == crate::index::spec_fingerprint(s1, o, n),
{
    assert(s2[o + n - 8] == s1[o + n - 8]);
    assert(s2[o + n - 7] == s1[o + n - 7]);
    assert(s2[o + n - 6] == s1[o + n - 6]);
    assert(s2[o + n - 5] == s1[o + n - 5]);
    assert(s2[o + n - 4] == s1[o + n - 4]);
    assert(s2[o + n - 3] == s1[o + n - 3]);
    assert(s2[o + n - 2] == s1[o + n - 2]);
    assert(s2[o + n - 1] == s1[o + n - 1]);
}

/// `ent_inv` does not read `anc_start`.
pub proof fn lemma_ent_inv_frame(a: &SortedIndex, b: &SortedIndex, ne: int, t: int)
    requires
        ent_inv(a, ne, t), a.keys@ == b.keys@, a.starts@ == b.starts@, a.fps@ == b.fps@,
        a.has_data@ == b.has_data@, a.attrs@ == b.attrs@, a.tags@ == b.tags@, a.ancs@ == b.ancs@,
    ensures
        ent_inv(b, ne, t),
{
    assert forall|i: int| 0 <= i < ne + t implies #[trigger] key_entry_ok(b, i) by {
        assert(key_entry_ok(a, i));
    }
}

/// The state after the last loop of `build` has `anc_ok`.
pub proof fn lemma_anc_ok(ix: &SortedIndex, ne: int, t: int)
    requires
        0 <= ne, 0 <= t, ent_inv(ix, ne, t), tail_inv(ix, ne, t, t + 1),
    ensures
        anc_ok(ix, ne + t),
{
    let m = ne + t;
    assert(ix.anc_start@[m] == t);
    assert forall|i: int, u: int|
        #![trigger ix.anc_start@[i], ix.ancs@[u]]
        0 <= i < m && ix.anc_start@[i] <= u && u + 1 < ix.anc_start@[i + 1]
        implies ix.ancs@[u] < ix.ancs@[u + 1] by {
        assert(ix.anc_start@[i + 1] <= t);
        assert(0 <= u);
    }
}

/// The state after the last loop of `build` is `ov_wf`.
pub proof fn lemma_assemble(ov: &Overlay, ne: int, t: int, nb: int)
    requires
        0 <= ne <= OVERLAY_MAX as int, 0 <= t <= (OVERLAY_MAX_ANCS as int) * ne,
        ent_inv(&ov.ix, ne, t), tail_inv(&ov.ix, ne, t, t + 1),
        ov.k as int == ne, ov.nbase as int == nb, nb + ne < u32::MAX as int,
    ensures
        ov_wf(ov),
{
    lemma_anc_ok(&ov.ix, ne, t);
    assert(ne + t < u32::MAX as int);
}

/// Spec of `Overlay::find`: the least `j < k` whose key is `s[o..o+n]`.
pub open spec fn spec_ov_find(ov: &Overlay, s: Seq<u8>, o: int, n: int) -> Option<u32> {
    spec_ov_find_from(ov, crate::index::spec_fingerprint(s, o, n), s, o, n, 0)
}

/// The ancestor run `ancs[t..hi]` of an added entity, searched for the key `s[o..o+n]`.
pub open spec fn spec_ov_anc_from(
    ov: &Overlay, q: u64, s: Seq<u8>, o: int, n: int, t: int, hi: int,
) -> bool
    decreases hi - t,
{
    if t < 0 || t >= hi || hi > ov.ix.ancs@.len() {
        false
    } else if crate::index::spec_cmp_at(&ov.ix, ov.ix.ancs@[t] as int, q, s, o, n) == 1 {
        true
    } else {
        spec_ov_anc_from(ov, q, s, o, n, t + 1, hi)
    }
}

/// `spec_ov_find_from` finds an entity below `k`.
pub proof fn lemma_ov_find_lt(ov: &Overlay, q: u64, s: Seq<u8>, o: int, n: int, j: int)
    ensures
        spec_ov_find_from(ov, q, s, o, n, j) matches Some(x) ==> x < ov.k,
    decreases ov.k - j,
{
    if 0 <= j < ov.k as int {
        lemma_ov_find_lt(ov, q, s, o, n, j + 1);
    }
}

/// Spec of `Overlay::is_ancestor`.
pub open spec fn spec_ov_anc(ov: &Overlay, j: int, s: Seq<u8>, o: int, n: int) -> bool {
    if j < 0 || j >= ov.k as int {
        false
    } else {
        let lo = crate::index::spec_rd_at(ov.ix.anc_start@, j) as int;
        let hi0 = crate::index::spec_rd_at(ov.ix.anc_start@, j + 1) as int;
        let hi = if hi0 <= ov.ix.ancs@.len() { hi0 } else { ov.ix.ancs@.len() as int };
        spec_ov_anc_from(ov, crate::index::spec_fingerprint(s, o, n), s, o, n, lo, hi)
    }
}
}

impl Overlay {
    /// The position `j < k` of the added entity with key bytes `s[o..o+n]`: the first, by a linear
    /// scan. `None` if there is none, including when `n < 8` or the range is not in `s`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == spec_ov_find(self, s@, o as int, n as int)
    ))]
    pub fn find(&self, s: &Vec<u8>, o: usize, n: usize) -> Option<u32> {
        let q = fingerprint(s, o, n);
        let k = self.k as usize;
        let mut j: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant j <= k, k == self.k as usize,
                spec_ov_find_from(self, q, s@, o as int, n as int, j as int)
                    == spec_ov_find(self, s@, o as int, n as int),
            decreases k - j
        ))]
        while j < k {
            if self.ix.cmp_at(j, q, s, o, n) == 1 {
                return Some(j as u32);
            }
            j += 1;
        }
        None
    }

    /// Is the entry with key bytes `s[o..o+n]` an ancestor of added entity `j`? A linear scan of
    /// the ancestor run. `false` if `j >= k`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == spec_ov_anc(self, j as int, s@, o as int, n as int)
    ))]
    pub fn is_ancestor(&self, j: usize, s: &Vec<u8>, o: usize, n: usize) -> bool {
        if j >= self.k as usize {
            return false;
        }
        let lo = rd_at(&self.ix.anc_start, j) as usize;
        let hi0 = rd_at(&self.ix.anc_start, j + 1) as usize;
        let hi = if hi0 <= self.ix.ancs.len() {
            hi0
        } else {
            self.ix.ancs.len()
        };
        let q = fingerprint(s, o, n);
        let mut t: usize = lo;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant hi <= self.ix.ancs.len(),
                spec_ov_anc_from(self, q, s@, o as int, n as int, t as int, hi as int)
                    == spec_ov_anc(self, j as int, s@, o as int, n as int),
            decreases hi - t
        ))]
        while t < hi {
            if self.ix.cmp_at(self.ix.ancs[t] as usize, q, s, o, n) == 1 {
                return true;
            }
            t += 1;
        }
        false
    }
}

/// The base `inner` with the overlay `ov` on top of it.
pub struct Overlaid<'a, E: Entities> {
    pub inner: &'a E,
    pub ov: &'a Overlay,
}

impl<'a, E: Entities> Entities for Overlaid<'a, E> {
    /// The overlay is searched first: an added entity is never a base entity (rule 5).
    #[allow(clippy::question_mark)]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures ov_wf(self.ov) ==> (spec_ov_find(self.ov, s@, o as int, n as int) matches Some(j)
            ==> j < self.ov.k && (self.ov.nbase as int) + (j as int) < u32::MAX
                && r == Some((self.ov.nbase + j) as u32))
    ))]
    #[inline]
    fn entity(&self, a: u32, s: &Vec<u8>, o: usize, n: usize) -> Option<u32> {
        match self.ov.find(s, o, n) {
            Some(j) => {
                proof! {
                    lemma_ov_find_lt(self.ov, crate::index::spec_fingerprint(s@, o as int, n as int),
                        s@, o as int, n as int, 0);
                }
                Some(self.ov.nbase.wrapping_add(j))
            }
            None => self.inner.entity(a, s, o, n),
        }
    }

    #[inline]
    fn attrs(&self, id: u32) -> u32 {
        if id < self.ov.nbase {
            self.inner.attrs(id)
        } else {
            rd_at(&self.ov.ix.attrs, (id - self.ov.nbase) as usize)
        }
    }

    #[inline]
    fn tags(&self, id: u32) -> u32 {
        if id < self.ov.nbase {
            self.inner.tags(id)
        } else {
            rd_at(&self.ov.ix.tags, (id - self.ov.nbase) as usize)
        }
    }

    #[inline]
    fn is_ancestor(&self, id: u32, s: &Vec<u8>, o: usize, n: usize) -> bool {
        if id < self.ov.nbase {
            self.inner.is_ancestor(id, s, o, n)
        } else {
            self.ov.is_ancestor((id - self.ov.nbase) as usize, s, o, n)
        }
    }

    #[inline]
    fn large(&self) -> bool {
        self.inner.large()
    }
}

/// `e.entity(s, o, n)` for any instance.
fn entity_of<E: Entities>(e: &E, s: &Vec<u8>, o: usize, n: usize) -> Option<u32> {
    e.entity(0, s, o, n)
}

/// `entity` through the [`Entities`] instance of [`Overlaid`]. Charon translates the instance from
/// this use (`verif/scripts/extract.sh` starts from here), as it does for `index_entity`.
pub fn overlaid_entity<E: Entities>(
    e: &E,
    ov: &Overlay,
    s: &Vec<u8>,
    o: usize,
    n: usize,
) -> Option<u32> {
    entity_of(&Overlaid { inner: e, ov }, s, o, n)
}

/// `(offset, length)` in `fe.buf` of item `t`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires t < usize::MAX,
    ensures r.0 <= U32MAX, r.1 <= U32MAX
))]
#[inline(always)]
fn item_span(off: &Vec<u32>, t: usize) -> (usize, usize) {
    let a = rd_at(off, t) as usize;
    let b = rd_at(off, t + 1) as usize;
    (a, if a <= b { b - a } else { 0 })
}

/// Phase 0: is `fe` a well-shaped [`KEntities`]? (`FeShape` of the design.)
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r ==> fe.off.len() >= 1 && fe.off.len() - 1 < U32MAX - 1
        && fe.buf.len() <= U32MAX && fe.attrs.len() <= fe.off.len() - 1
))]
fn fe_shape_ok(fe: &KEntities) -> bool {
    if fe.off.len() == 0 {
        return false;
    }
    let ni = fe.off.len() - 1;
    if ni >= U32MAX - 1 || fe.buf.len() > U32MAX {
        return false;
    }
    if items_ok(&fe.buf, &fe.off, ni) != 0 {
        return false;
    }
    let ne = fe.attrs.len();
    if fe.tags.len() != ne || ne > ni || fe.pst.len() != ne + 1 {
        return false;
    }
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= ne, fe.pst.len() == ne + 1,
        decreases ne - j
    ))]
    while j < ne {
        if fe.pst[j] > fe.pst[j + 1] {
            return false;
        }
        j += 1;
    }
    (fe.pst[0] as usize) >= ne && (fe.pst[ne] as usize) <= ni
}

/// Rule 3: is the key `(o, n)` of `fe.buf` the key of one of the items `0..i`?
fn key_before(fe: &KEntities, i: usize, o: usize, n: usize) -> bool {
    let mut i2: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i2 <= i,
        decreases i - i2
    ))]
    while i2 < i {
        let (o2, n2) = item_span(&fe.off, i2);
        if key_cmp(&fe.buf, o2, n2, &fe.buf, o, n) == 1 {
            return true;
        }
        i2 += 1;
    }
    false
}

/// Is the key `(o, n)` of `fe.buf` the key of one of the added items `0..ne`?
fn key_among_added(fe: &KEntities, ne: usize, o: usize, n: usize) -> bool {
    let mut m: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant m <= ne,
        decreases ne - m
    ))]
    while m < ne {
        let (o2, n2) = item_span(&fe.off, m);
        if key_cmp(&fe.buf, o2, n2, &fe.buf, o, n) == 1 {
            return true;
        }
        m += 1;
    }
    false
}

/// Rule 9: is some parent item `ps..pe` of `fe` the key of one of the added items `0..ne`?
fn parent_is_added(fe: &KEntities, ne: usize, ps: usize, pe: usize) -> bool {
    let mut found = false;
    let mut t: usize = ps;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        decreases pe - t
    ))]
    while t < pe && !found {
        let (o, n) = item_span(&fe.off, t);
        found = key_among_added(fe, ne, o, n);
        t += 1;
    }
    found
}

/// Rules 2 to 6 and 9 for added entity `i`, in this order.
#[cfg_attr(verus_keep_ghost, verus_spec(requires i < OVERLAY_MAX))]
fn validate_one(
    base: &SortedIndex,
    fe: &KEntities,
    ne: usize,
    i: usize,
) -> Result<(), OverlayError> {
    let (o, n) = item_span(&fe.off, i);
    if n < 8 {
        return Err(OverlayError::ShortKey(i as u32));
    }
    if key_before(fe, i, o, n) {
        return Err(OverlayError::DuplicateAdded(i as u32));
    }
    let ps = rd_at(&fe.pst, i) as usize;
    let pe = rd_at(&fe.pst, i + 1) as usize;
    let np = if ps <= pe { pe - ps } else { 0 };
    if np > OVERLAY_MAX_PARENTS {
        return Err(OverlayError::TooManyParents(i as u32));
    }
    if let Some(x) = base.find(&fe.buf, o, n) {
        if flag_at(&base.has_data, x as usize) {
            return Err(OverlayError::InBase(i as u32));
        }
        if np > 0 {
            return Err(OverlayError::NamedByBase(i as u32));
        }
    }
    if parent_is_added(fe, ne, ps, pe) {
        return Err(OverlayError::ParentIsAdded(i as u32));
    }
    Ok(())
}

/// Phase A: rules 1 to 6 and 9, in the order of the design.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r is Ok ==> ne <= OVERLAY_MAX
))]
fn validate(base: &SortedIndex, fe: &KEntities, ne: usize) -> Result<(), OverlayError> {
    if ne > OVERLAY_MAX {
        return Err(OverlayError::TooMany);
    }
    let mut res: Result<(), OverlayError> = Ok(());
    let mut ok = true;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ne, ne <= OVERLAY_MAX,
        decreases ne - i
    ))]
    while i < ne && ok {
        match validate_one(base, fe, ne, i) {
            Ok(()) => {}
            Err(e) => {
                res = Err(e);
                ok = false;
            }
        }
        i += 1;
    }
    res
}

/// A key of the closure, by reference: `r < ni` is item `r` of `fe`, and `r >= ni` is entry
/// `r - ni` of the base. `(in the base, offset, length)` of its bytes.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires r < usize::MAX,
    ensures res.1 <= U32MAX
))]
#[inline(always)]
fn ref_span(base: &SortedIndex, fe: &KEntities, ni: usize, r: usize) -> (bool, usize, usize) {
    if r < ni {
        let (o, n) = item_span(&fe.off, r);
        (false, o, n)
    } else {
        let (o, n) = base.key(r - ni);
        (true, o, n)
    }
}

/// Are the bytes of the keys `(ba, oa, na)` and `(bb, ob, nb)` (`ref_span`) equal?
fn span_eq(
    base: &SortedIndex,
    fe: &KEntities,
    ba: bool,
    oa: usize,
    na: usize,
    bb: bool,
    ob: usize,
    nb: usize,
) -> bool {
    if ba {
        if bb {
            key_cmp(&base.keys, oa, na, &base.keys, ob, nb) == 1
        } else {
            key_cmp(&base.keys, oa, na, &fe.buf, ob, nb) == 1
        }
    } else {
        if bb {
            key_cmp(&fe.buf, oa, na, &base.keys, ob, nb) == 1
        } else {
            key_cmp(&fe.buf, oa, na, &fe.buf, ob, nb) == 1
        }
    }
}

/// Is the key of reference `r` one of the `cnt[j]` keys of `a[j * OVERLAY_MAX_ANCS ..]`?
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires j < OVERLAY_MAX, r < usize::MAX, ni <= U32MAX
))]
fn contains_ref(
    base: &SortedIndex,
    fe: &KEntities,
    ni: usize,
    a: &Vec<u32>,
    cnt: &Vec<u32>,
    j: usize,
    r: usize,
) -> bool {
    let (br, or, nr) = ref_span(base, fe, ni, r);
    let c = rd_at(cnt, j) as usize;
    let mut t: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant t <= c, j < OVERLAY_MAX, ni <= U32MAX,
        decreases c - t
    ))]
    while t < c && t < OVERLAY_MAX_ANCS {
        let x = rd_at(a, j * OVERLAY_MAX_ANCS + t) as usize;
        let (bx, ox, nx) = ref_span(base, fe, ni, x);
        if span_eq(base, fe, bx, ox, nx, br, or, nr) {
            return true;
        }
        t += 1;
    }
    false
}

/// Add the key of reference `r` to the ancestors of added entity `j` unless the bytes are there.
/// `tot` over-approximates the key bytes of the overlay.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires j < OVERLAY_MAX, r < usize::MAX, ni <= U32MAX, *old(tot) <= U32MAX,
    ensures *final(tot) <= U32MAX
))]
fn add_unique(
    base: &SortedIndex,
    fe: &KEntities,
    ni: usize,
    a: &mut Vec<u32>,
    cnt: &mut Vec<u32>,
    j: usize,
    r: usize,
    tot: &mut usize,
) -> Result<(), OverlayError> {
    if contains_ref(base, fe, ni, a, cnt, j, r) {
        return Ok(());
    }
    let c = rd_at(cnt, j) as usize;
    if c >= OVERLAY_MAX_ANCS {
        return Err(OverlayError::TooManyAncestors(j as u32));
    }
    let (_, _, nr) = ref_span(base, fe, ni, r);
    if *tot >= U32MAX || nr >= U32MAX - *tot {
        return Err(OverlayError::TooLarge);
    }
    *tot += nr;
    let slot = j * OVERLAY_MAX_ANCS + c;
    if slot < a.len() && j < cnt.len() {
        a[slot] = r as u32;
        cnt[j] = (c + 1) as u32;
    }
    Ok(())
}

/// Add the base entries `ancs[lo..hi]` of the base, as references, to the list of `j`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires j < OVERLAY_MAX, ni <= U32MAX, *old(tot) <= U32MAX, hi <= base.ancs.len(),
    ensures *final(tot) <= U32MAX
))]
fn add_run(
    base: &SortedIndex,
    fe: &KEntities,
    ni: usize,
    a: &mut Vec<u32>,
    cnt: &mut Vec<u32>,
    j: usize,
    lo: usize,
    hi: usize,
    tot: &mut usize,
) -> Result<(), OverlayError> {
    let mut res: Result<(), OverlayError> = Ok(());
    let mut ok = true;
    let mut x: usize = lo;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant hi <= base.ancs.len(), ni <= U32MAX, j < OVERLAY_MAX, *tot <= U32MAX,
        decreases hi - x
    ))]
    while x < hi && ok {
        let r = ni + base.ancs[x] as usize;
        match add_unique(base, fe, ni, a, cnt, j, r, tot) {
            Ok(()) => {}
            Err(e) => {
                res = Err(e);
                ok = false;
            }
        }
        x += 1;
    }
    res
}

/// The base ancestors of the base entity with key `(o, n)` of `fe.buf`, if there is one, added to
/// the list of `j`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires j < OVERLAY_MAX, ni <= U32MAX, *old(tot) <= U32MAX,
    ensures *final(tot) <= U32MAX
))]
fn add_base_ancestors(
    base: &SortedIndex,
    fe: &KEntities,
    ni: usize,
    a: &mut Vec<u32>,
    cnt: &mut Vec<u32>,
    j: usize,
    o: usize,
    n: usize,
    tot: &mut usize,
) -> Result<(), OverlayError> {
    match base.entity(0, &fe.buf, o, n) {
        Some(b) => {
            let lo = rd_at(&base.anc_start, b as usize) as usize;
            let hi0 = rd_at(&base.anc_start, b as usize + 1) as usize;
            let hi = if hi0 <= base.ancs.len() {
                hi0
            } else {
                base.ancs.len()
            };
            add_run(base, fe, ni, a, cnt, j, lo, hi, tot)
        }
        None => Ok(()),
    }
}

/// B1 for added entity `j`: its direct parents, and the base ancestors of the parents that are
/// base entities.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires j < OVERLAY_MAX, ni <= U32MAX, *old(tot) <= U32MAX,
    ensures *final(tot) <= U32MAX
))]
fn close_one(
    base: &SortedIndex,
    fe: &KEntities,
    ni: usize,
    a: &mut Vec<u32>,
    cnt: &mut Vec<u32>,
    j: usize,
    tot: &mut usize,
) -> Result<(), OverlayError> {
    let ps = rd_at(&fe.pst, j) as usize;
    let pe = rd_at(&fe.pst, j + 1) as usize;
    let mut res: Result<(), OverlayError> = Ok(());
    let mut ok = true;
    let mut t: usize = ps;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant ni <= U32MAX, j < OVERLAY_MAX, *tot <= U32MAX, pe <= U32MAX,
        decreases pe - t
    ))]
    while t < pe && ok {
        match add_unique(base, fe, ni, a, cnt, j, t, tot) {
            Ok(()) => {
                let (o, n) = item_span(&fe.off, t);
                match add_base_ancestors(base, fe, ni, a, cnt, j, o, n, tot) {
                    Ok(()) => {}
                    Err(e) => {
                        res = Err(e);
                        ok = false;
                    }
                }
            }
            Err(e) => {
                res = Err(e);
                ok = false;
            }
        }
        t += 1;
    }
    res
}

/// Phase B: the direct parents of each added entity and the base ancestors of the parents that are
/// base entities. No parent is an added entity (rule 9), so this is the whole closure.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires ne <= OVERLAY_MAX, ni <= U32MAX, *old(tot) <= U32MAX,
    ensures *final(tot) <= U32MAX
))]
fn close_direct(
    base: &SortedIndex,
    fe: &KEntities,
    ni: usize,
    ne: usize,
    a: &mut Vec<u32>,
    cnt: &mut Vec<u32>,
    tot: &mut usize,
) -> Result<(), OverlayError> {
    let mut res: Result<(), OverlayError> = Ok(());
    let mut ok = true;
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= ne, ne <= OVERLAY_MAX, ni <= U32MAX, *tot <= U32MAX,
        decreases ne - j
    ))]
    while j < ne && ok {
        match close_one(base, fe, ni, a, cnt, j, tot) {
            Ok(()) => {}
            Err(e) => {
                res = Err(e);
                ok = false;
            }
        }
        j += 1;
    }
    res
}

/// Append the bytes `src[o..o+n]` as one entry key of `ix`: the bytes, the end offset, the
/// fingerprint. Fails if the key has fewer than 8 bytes or the key bytes would pass `u32::MAX`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires keys_ok(old(ix), old(ix).fps@.len() as int),
    ensures r is Ok ==> keys_ok(final(ix), old(ix).fps@.len() as int + 1),
        final(ix).has_data@ == old(ix).has_data@, final(ix).attrs@ == old(ix).attrs@,
        final(ix).tags@ == old(ix).tags@, final(ix).anc_start@ == old(ix).anc_start@,
        final(ix).ancs@ == old(ix).ancs@
))]
fn push_key(ix: &mut SortedIndex, src: &Vec<u8>, o: usize, n: usize) -> Result<(), OverlayError> {
    let start = ix.keys.len();
    if n < 8 {
        return Err(OverlayError::Malformed);
    }
    if start >= U32MAX || n >= U32MAX - start || o > U32MAX {
        return Err(OverlayError::TooLarge);
    }
    proof_decl! { let ghost keys0 = ix.keys@; }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, o <= U32MAX, n < U32MAX - start, start == keys0.len(),
            ix.keys@.len() == start + i,
            forall|x: int| 0 <= x < start ==> #[trigger] ix.keys@[x] == keys0[x],
            ix.starts@ == old(ix).starts@, ix.fps@ == old(ix).fps@,
            ix.has_data@ == old(ix).has_data@, ix.attrs@ == old(ix).attrs@,
            ix.tags@ == old(ix).tags@, ix.anc_start@ == old(ix).anc_start@,
            ix.ancs@ == old(ix).ancs@,
        decreases n - i
    ))]
    while i < n {
        ix.keys.push(rd_u8(src, o + i));
        i += 1;
    }
    proof_decl! { let ghost st0 = ix.starts@; let ghost fp0 = ix.fps@; }
    ix.starts.push((start + n) as u32);
    let f = fingerprint(&ix.keys, start, n);
    ix.fps.push(f);
    proof! {
        let m = fp0.len() as int;
        assert(ix.starts@ == st0.push((start + n) as u32));
        assert(ix.fps@ == fp0.push(f));
        assert(st0[m] == start);
        assert forall|x: int| 0 <= x < m + 1 implies #[trigger] key_entry_ok(ix, x) by {
            if x < m {
                assert(key_entry_ok(old(ix), x));
                assert(ix.starts@[x] == st0[x]);
                assert(ix.starts@[x + 1] == st0[x + 1]);
                assert(ix.fps@[x] == fp0[x]);
                assert(st0[x + 1] <= st0[m]);
                lemma_fp_prefix(keys0, ix.keys@, st0[x] as int, (st0[x + 1] - st0[x]) as int);
            }
        }
        assert forall|i: int| 0 <= i <= m + 1 implies #[trigger] ix.starts@[i] <= ix.starts@[m + 1] by {
            if i <= m {
                assert(ix.starts@[i] == st0[i]);
            }
        }
        assert(ix.starts@.len() == m + 2);
        assert(ix.fps@.len() == m + 1);
        assert(ix.keys@.len() == start + n);
        assert(ix.starts@[m + 1] == start + n);
        assert(ix.starts@[m + 1] == ix.keys@.len());
        assert(keys_ok(ix, m + 1));
    }
    Ok(())
}

/// `(offset, length, attribute address, tag address)` of added entity `i`.
#[cfg_attr(verus_keep_ghost, verus_spec(requires i < usize::MAX))]
fn added_at(fe: &KEntities, i: usize) -> (usize, usize, u32, u32) {
    let (o, n) = item_span(&fe.off, i);
    (o, n, rd_at(&fe.attrs, i), rd_at(&fe.tags, i))
}

/// Push the entries of the added entities `0..ne`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires ne <= OVERLAY_MAX, old(ov).ix.starts@.len() == 1, old(ov).ix.starts@[0] == 0,
        old(ov).ix.keys@.len() == 0, old(ov).ix.fps@.len() == 0, old(ov).ix.has_data@.len() == 0,
        old(ov).ix.attrs@.len() == 0, old(ov).ix.tags@.len() == 0,
        old(ov).ix.anc_start@.len() == 0, old(ov).ix.ancs@.len() == 0,
    ensures r is Ok ==> ent_inv(&final(ov).ix, ne as int, 0) && final(ov).ix.anc_start@.len() == 0,
        final(ov).nbase == old(ov).nbase, final(ov).k == old(ov).k
))]
fn build_added(fe: &KEntities, ne: usize, ov: &mut Overlay) -> Result<(), OverlayError> {
    let mut res: Result<(), OverlayError> = Ok(());
    let mut ok = true;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= ne, ne <= OVERLAY_MAX,
            ok ==> keys_ok(&ov.ix, i as int), ok ==> ov.ix.has_data@.len() == i,
            ok ==> ov.ix.attrs@.len() == i, ok ==> ov.ix.tags@.len() == i,
            ok ==> (forall|x: int| 0 <= x < i ==> #[trigger] ov.ix.has_data@[x]),
            ov.ix.anc_start@.len() == 0, ov.ix.ancs@.len() == 0,
            ov.nbase == old(ov).nbase, ov.k == old(ov).k,
            res is Ok <==> ok,
        decreases ne - i
    ))]
    while i < ne && ok {
        let (o, n, at, tg) = added_at(fe, i);
        proof_decl! { let ghost hd0 = ov.ix.has_data@; }
        match push_key(&mut ov.ix, &fe.buf, o, n) {
            Ok(()) => {
                proof_decl! { let ghost ix1 = ov.ix; }
                ov.ix.has_data.push(true);
                ov.ix.attrs.push(at);
                ov.ix.tags.push(tg);
                proof! {
                    assert(ov.ix.keys@ == ix1.keys@ && ov.ix.starts@ == ix1.starts@
                        && ov.ix.fps@ == ix1.fps@);
                    assert(ov.ix.has_data@ == hd0.push(true));
                    assert forall|x: int| 0 <= x < i + 1 implies #[trigger] ov.ix.has_data@[x] by {
                        if x < i {
                            assert(ov.ix.has_data@[x] == hd0[x]);
                        }
                    }
                    assert forall|x: int| 0 <= x < i + 1 implies
                        #[trigger] key_entry_ok(&ov.ix, x) by {
                        assert(key_entry_ok(&ix1, x));
                    }
                }
            }
            Err(e) => {
                res = Err(e);
                ok = false;
            }
        }
        i += 1;
    }
    res
}

/// Push the occurrence entries of the `c` ancestors of added entity `j`, which are the entries
/// `ne + total ..`, and their ids to `ancs`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires ne <= OVERLAY_MAX, j < ne, c <= OVERLAY_MAX_ANCS, ni <= U32MAX,
        ent_inv(&old(ov).ix, ne as int, *old(total) as int),
        *old(total) + c <= OVERLAY_MAX * OVERLAY_MAX_ANCS,
    ensures r is Ok ==> ent_inv(&final(ov).ix, ne as int, *final(total) as int),
        r is Ok ==> *final(total) == *old(total) + c,
        *final(total) >= *old(total), *final(total) <= *old(total) + c,
        final(ov).ix.anc_start@ == old(ov).ix.anc_start@,
        final(ov).nbase == old(ov).nbase, final(ov).k == old(ov).k
))]
fn build_run(
    base: &SortedIndex,
    fe: &KEntities,
    ni: usize,
    ne: usize,
    a: &Vec<u32>,
    j: usize,
    c: usize,
    total: &mut usize,
    ov: &mut Overlay,
) -> Result<(), OverlayError> {
    let mut res: Result<(), OverlayError> = Ok(());
    let mut ok = true;
    let mut t: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant t <= c, c <= OVERLAY_MAX_ANCS, ni <= U32MAX, j < ne, ne <= OVERLAY_MAX,
            *total >= *old(total), *total <= *old(total) + t, ok ==> *total == *old(total) + t,
            *old(total) + c <= OVERLAY_MAX * OVERLAY_MAX_ANCS,
            ok ==> ent_inv(&ov.ix, ne as int, *total as int),
            ov.ix.anc_start@ == old(ov).ix.anc_start@,
            ov.nbase == old(ov).nbase, ov.k == old(ov).k,
            res is Ok <==> ok,
        decreases c - t
    ))]
    while t < c && ok {
        let r = rd_at(a, j * OVERLAY_MAX_ANCS + t) as usize;
        let (br, o, n) = ref_span(base, fe, ni, r);
        let pushed = if br {
            push_key(&mut ov.ix, &base.keys, o, n)
        } else {
            push_key(&mut ov.ix, &fe.buf, o, n)
        };
        match pushed {
            Ok(()) => {
                proof_decl! { let ghost ix1 = ov.ix; }
                ov.ix.has_data.push(false);
                ov.ix.attrs.push(0);
                ov.ix.tags.push(0);
                ov.ix.ancs.push((ne + *total) as u32);
                *total += 1;
                proof! {
                    let m = ne as int + *total as int;
                    assert(ov.ix.has_data@ == ix1.has_data@.push(false));
                    assert(ov.ix.ancs@ == ix1.ancs@.push((ne + *total - 1) as u32));
                    assert forall|x: int| 0 <= x < m implies
                        (#[trigger] ov.ix.has_data@[x] <==> x < ne as int) by {
                        if x < m - 1 {
                            assert(ov.ix.has_data@[x] == ix1.has_data@[x]);
                        }
                    }
                    assert forall|x: int| 0 <= x < *total as int implies
                        #[trigger] ov.ix.ancs@[x] == ne as int + x by {
                        if x < *total as int - 1 {
                            assert(ov.ix.ancs@[x] == ix1.ancs@[x]);
                        }
                    }
                    assert forall|x: int| 0 <= x < m implies #[trigger] key_entry_ok(&ov.ix, x) by {
                        assert(key_entry_ok(&ix1, x));
                    }
                }
            }
            Err(e) => {
                res = Err(e);
                ok = false;
            }
        }
        t += 1;
    }
    res
}

/// Phase C: fill `ov` from the validated entities and their closed ancestor lists.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires ne <= OVERLAY_MAX, ni <= U32MAX, base.has_data.len() + ne < U32MAX,
    ensures r is Ok ==> ov_wf(final(ov))
))]
fn build(
    base: &SortedIndex,
    fe: &KEntities,
    ni: usize,
    ne: usize,
    a: &Vec<u32>,
    cnt: &Vec<u32>,
    ov: &mut Overlay,
) -> Result<(), OverlayError> {
    ov.nbase = base.has_data.len() as u32;
    ov.k = ne as u32;
    ov.ix.keys.clear();
    ov.ix.starts.clear();
    ov.ix.fps.clear();
    ov.ix.has_data.clear();
    ov.ix.attrs.clear();
    ov.ix.tags.clear();
    ov.ix.anc_start.clear();
    ov.ix.ancs.clear();
    ov.ix.starts.push(0);
    match build_added(fe, ne, ov) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    // The run of each added entity starts after the runs before it; entry `ne + t` holds the
    // `t`-th key of the occurrences in the order of the runs.
    let mut total: usize = 0;
    let mut res: Result<(), OverlayError> = Ok(());
    let mut ok = true;
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= ne, ne <= OVERLAY_MAX, ni <= U32MAX, total <= OVERLAY_MAX_ANCS * j,
            ok ==> ent_inv(&ov.ix, ne as int, total as int),
            ok ==> run_inv(&ov.ix, j as int, total as int),
            ov.nbase as int == base.has_data.len() as int, ov.k as int == ne as int,
            res is Ok <==> ok,
        decreases ne - j
    ))]
    while j < ne && ok {
        proof_decl! { let ghost as0 = ov.ix.anc_start@; let ghost ix0 = ov.ix; }
        ov.ix.anc_start.push(total as u32);
        proof! {
            lemma_ent_inv_frame(&ix0, &ov.ix, ne as int, total as int);
            assert(total + OVERLAY_MAX_ANCS <= OVERLAY_MAX_ANCS * (j + 1)) by (nonlinear_arith)
                requires total <= OVERLAY_MAX_ANCS * j;
            assert(OVERLAY_MAX_ANCS * (j + 1) <= OVERLAY_MAX * OVERLAY_MAX_ANCS) by (nonlinear_arith)
                requires j < ne, ne <= OVERLAY_MAX;
            assert(ov.ix.anc_start@ == as0.push(total as u32));
            assert forall|x: int| 0 <= x < j as int + 1 implies
                #[trigger] ov.ix.anc_start@[x] <= total as int by {
                if x < j as int {
                    assert(ov.ix.anc_start@[x] == as0[x]);
                }
            }
            assert forall|x: int| 0 <= x && x + 1 < j as int + 1 implies
                #[trigger] ov.ix.anc_start@[x] <= ov.ix.anc_start@[x + 1] by {
                assert(ov.ix.anc_start@[x] == as0[x]);
                if x + 1 < j as int {
                    assert(ov.ix.anc_start@[x + 1] == as0[x + 1]);
                }
            }
        }
        let c = rd_at(cnt, j) as usize;
        let c = if c <= OVERLAY_MAX_ANCS {
            c
        } else {
            OVERLAY_MAX_ANCS
        };
        match build_run(base, fe, ni, ne, a, j, c, &mut total, ov) {
            Ok(()) => {}
            Err(e) => {
                res = Err(e);
                ok = false;
            }
        }
        j += 1;
    }
    if !ok {
        return res;
    }
    // The occurrence entries have empty runs.
    let mut x: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant x <= total + 1, total <= OVERLAY_MAX_ANCS * ne, ne <= OVERLAY_MAX,
            ent_inv(&ov.ix, ne as int, total as int),
            ov.nbase as int == base.has_data.len() as int, ov.k as int == ne as int,
            tail_inv(&ov.ix, ne as int, total as int, x as int),
        decreases total + 1 - x
    ))]
    while x < total + 1 {
        proof_decl! { let ghost as0 = ov.ix.anc_start@; let ghost ix0 = ov.ix; }
        ov.ix.anc_start.push(total as u32);
        proof! {
            lemma_ent_inv_frame(&ix0, &ov.ix, ne as int, total as int);
            let n1 = ne as int + x as int;
            assert(total <= 1024) by (nonlinear_arith)
                requires total <= OVERLAY_MAX_ANCS * ne, ne <= OVERLAY_MAX;
            assert(ov.ix.anc_start@ == as0.push(total as u32));
            assert forall|y: int| 0 <= y < n1 + 1 implies
                #[trigger] ov.ix.anc_start@[y] == (if y < n1 { as0[y] } else { total as u32 }) by {}
            assert forall|y: int| 0 <= y < ne as int implies
                #[trigger] ov.ix.anc_start@[y] <= total by {
                assert(as0[y] <= total);
            }
            assert forall|y: int| ne as int <= y < n1 + 1 implies
                #[trigger] ov.ix.anc_start@[y] == total by {
                if y < n1 {
                    assert(as0[y] == total);
                }
            }
            assert forall|y: int| 0 <= y && y + 1 < n1 + 1 implies
                #[trigger] ov.ix.anc_start@[y] <= ov.ix.anc_start@[y + 1] by {
                if y + 1 < n1 {
                    assert(as0[y] <= as0[y + 1]);
                } else if y < ne as int {
                    assert(as0[y] <= total);
                } else {
                    assert(as0[y] == total);
                }
            }
        }
        x += 1;
    }
    proof! { lemma_assemble(ov, ne as int, total as int, base.has_data.len() as int); }
    Ok(())
}

/// Build `ov` from the added entities `fe`, whose parents are direct, on top of `base`.
///
/// `fe` is the [`KEntities`] shape of `build_index`, with the parents of entity `i` the items
/// `pst[i]..pst[i+1]` and `attrs[i]`, `tags[i]` the addresses of its records in the request
/// segment. It is not trusted: it is checked first (`Malformed`). `sc` is scratch, `ov` the result.
/// On `Err` the contents of both are unspecified, and the next call clears them.
///
/// The checks, in this order: `fe` is well-shaped; rule 1; for each added entity in order, rules 2
/// to 6 and 9; `nbase + k` and the reference range fit in `u32`; then the closure, which reports rule 7 or
/// rule 8 for the first entity that exceeds them.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r is Ok ==> ov_wf(final(ov))
))]
pub fn prepare_overlay(
    base: &SortedIndex,
    fe: &KEntities,
    sc: &mut KEntities,
    ov: &mut Overlay,
) -> Result<(), OverlayError> {
    if !fe_shape_ok(fe) {
        return Err(OverlayError::Malformed);
    }
    let ni = fe.off.len() - 1;
    let ne = fe.attrs.len();
    match validate(base, fe, ne) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    let nb = base.has_data.len();
    if nb >= U32MAX || nb + ne >= U32MAX || nb + ni >= U32MAX {
        return Err(OverlayError::TooLarge);
    }
    sc.buf.clear();
    sc.off.clear();
    sc.tags.clear();
    sc.pst.clear();
    sc.pst.resize(ne * OVERLAY_MAX_ANCS, 0);
    sc.attrs.clear();
    sc.attrs.resize(ne, 0);
    let mut tot: usize = fe.buf.len();
    match close_direct(base, fe, ni, ne, &mut sc.pst, &mut sc.attrs, &mut tot) {
        Ok(()) => {}
        Err(e) => return Err(e),
    }
    build(base, fe, ni, ne, &sc.pst, &sc.attrs, ov)
}

/// Does every added entity pass the schema check of the entity-type or action it has? The
/// attribute and tag records are in the request segment `rq`. As in `schema::check_entities`,
/// the schema's actions need not be among the entities.
pub fn check_overlay(ks: &KSchema, st: &Vec<u8>, rq: &Vec<u8>, ov: &Overlay) -> bool {
    let li: Vec<u8> = Vec::new();
    let wk: Vec<u8> = Vec::new();
    let k = ov.k as usize;
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= k, k == ov.k as usize,
        decreases k - j
    ))]
    while j < k {
        if !check_entity(ks, st, rq, &li, &wk, &ov.ix, j) {
            return false;
        }
        j += 1;
    }
    true
}

#[cfg(test)]
mod tests {
    extern crate std;

    use super::*;
    use crate::build_index::build_index;
    use alloc::collections::BTreeSet;
    use std::vec;

    /// A 12-byte key; keys `a` and `b` share their fingerprint (the last 8 bytes) when
    /// `a % 7 == b % 7`, so lookups compare lengths and words.
    fn key(a: u32) -> Vec<u8> {
        let mut k = Vec::new();
        k.extend_from_slice(&(a / 7).to_le_bytes());
        k.extend_from_slice(&(a % 7).to_le_bytes());
        k.extend_from_slice(&0u32.to_le_bytes());
        k
    }

    type Ent = (u32, std::vec::Vec<u32>);

    fn ent(a: u32, parents: &[u32]) -> Ent {
        (a, parents.to_vec())
    }

    /// The `KEntities` of `es`: the keys of the entities, then the parent items. Entity `a` has the
    /// attribute address `100 + a` and the tag address `200 + a`.
    fn flat(es: &[Ent]) -> KEntities {
        let mut keys: std::vec::Vec<std::vec::Vec<u8>> = es.iter().map(|e| key(e.0)).collect();
        let mut pst = Vec::new();
        for e in es {
            pst.push(keys.len() as u32);
            keys.extend(e.1.iter().map(|&p| key(p)));
        }
        pst.push(keys.len() as u32);
        let mut buf = Vec::new();
        let mut off = vec![0u32];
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

    fn empty_kent() -> KEntities {
        KEntities {
            buf: Vec::new(),
            off: Vec::new(),
            pst: Vec::new(),
            attrs: Vec::new(),
            tags: Vec::new(),
        }
    }

    fn base_of(es: &[Ent]) -> SortedIndex {
        let ix = build_index(flat(es)).unwrap();
        assert!(ix.check());
        ix
    }

    fn prep(base: &SortedIndex, added: &[Ent]) -> Result<Overlay, OverlayError> {
        let mut sc = empty_kent();
        let mut ov = Overlay::default();
        prepare_overlay(base, &flat(added), &mut sc, &mut ov).map(|()| ov)
    }

    fn err(base: &SortedIndex, added: &[Ent]) -> OverlayError {
        prep(base, added).err().expect("rejected")
    }

    /// The invariant of the layout of the module documentation, as the design's `ov_wf`.
    fn assert_wf(ov: &Overlay) {
        let ix = &ov.ix;
        let m = ix.has_data.len();
        let k = ov.k as usize;
        assert!(k <= OVERLAY_MAX && k <= m && ov.nbase as usize + k < u32::MAX as usize);
        assert_eq!((ix.attrs.len(), ix.tags.len(), ix.fps.len()), (m, m, m));
        assert_eq!((ix.starts.len(), ix.anc_start.len()), (m + 1, m + 1));
        for i in 0..m {
            assert!(ix.starts[i] <= ix.starts[i + 1] && ix.anc_start[i] <= ix.anc_start[i + 1]);
            let (p, n) = ix.key(i);
            assert!(n >= 8);
            assert_eq!(ix.fps[i], fingerprint(&ix.keys, p, n));
            assert_eq!(ix.has_data[i], i < k);
            let run = &ix.ancs[ix.anc_start[i] as usize..ix.anc_start[i + 1] as usize];
            assert!(run.windows(2).all(|w| w[0] < w[1]) && run.iter().all(|&a| (a as usize) < m));
            if i >= k {
                assert!(run.is_empty() && ix.attrs[i] == 0 && ix.tags[i] == 0);
            }
        }
        assert!(ix.starts[m] as usize <= ix.keys.len());
        assert!(ix.anc_start[m] as usize <= ix.ancs.len());
    }

    /// `find` and `is_ancestor` against a direct scan, on keys that share a fingerprint and a
    /// length, out-of-range entities and ranges.
    #[test]
    fn find_and_is_ancestor_against_a_model() {
        let base = base_of(&[ent(3, &[]), ent(10, &[3]), ent(0, &[])]);
        // Keys 21 and 28 have the fingerprint of key 0, and 7, 14 of key 0 as well.
        let added = [ent(21, &[10, 7]), ent(28, &[7]), ent(35, &[])];
        let ov = prep(&base, &added).unwrap();
        assert_wf(&ov);
        let universe: std::vec::Vec<u32> = (0..60).collect();
        let names: std::vec::Vec<u32> = added.iter().map(|e| e.0).collect();
        for &u in &universe {
            let q = key(u);
            let want = names.iter().position(|&x| x == u).map(|j| j as u32);
            assert_eq!(ov.find(&q, 0, q.len()), want, "find {u}");
            // the same key inside a longer buffer
            let mut padded = vec![9u8; 5];
            padded.extend_from_slice(&q);
            padded.extend_from_slice(&[1, 2, 3]);
            assert_eq!(ov.find(&padded, 5, 12), want);
            for j in 0..added.len() + 3 {
                let anc = j < added.len() && ov.is_ancestor(j, &q, 0, q.len());
                let want = j < added.len() && {
                    // 21 -> 10 -> 3, 21 -> 7; 28 -> 7
                    let set: &[u32] = match j {
                        0 => &[10, 7, 3],
                        1 => &[7],
                        _ => &[],
                    };
                    set.contains(&u)
                };
                assert_eq!(anc, want, "ancestor {u} of {j}");
                assert_eq!(ov.is_ancestor(j, &q, 0, q.len()), want);
            }
        }
        // ranges that are too short, or not in the vector
        let q = key(21);
        assert_eq!(ov.find(&q, 0, 7), None);
        assert_eq!(ov.find(&q, 1, 12), None);
        assert_eq!(ov.find(&q, 13, 12), None);
        assert_eq!(ov.find(&q, usize::MAX, 12), None);
        assert_eq!(ov.find(&q, 0, usize::MAX), None);
        assert!(!ov.is_ancestor(0, &q, 0, 7));
        assert!(!ov.is_ancestor(0, &key(28), 3, 12));
        assert!(!ov.is_ancestor(3, &key(28), 0, 12));
        assert!(!ov.is_ancestor(usize::MAX - 1, &key(28), 0, 12));
    }

    /// `Overlaid` answers from the overlay for an added key and from the base otherwise.
    #[test]
    fn overlaid_answers() {
        let base = base_of(&[ent(3, &[5]), ent(10, &[3])]);
        let nb = base.has_data.len() as u32;
        let ov = prep(&base, &[ent(21, &[10]), ent(22, &[])]).unwrap();
        let o = Overlaid {
            inner: &base,
            ov: &ov,
        };
        let at = |a: u32| {
            let k = key(a);
            o.entity(0, &k, 0, k.len())
        };
        assert_eq!(at(21), Some(nb));
        assert_eq!(at(22), Some(nb + 1));
        assert_eq!(at(10), base.entity(0, &key(10), 0, 12));
        assert_eq!(at(5), None, "a parent only");
        assert_eq!(at(77), None);
        assert_eq!(o.attrs(nb), 121);
        assert_eq!(o.tags(nb + 1), 222);
        let b10 = at(10).unwrap();
        assert_eq!(o.attrs(b10), 110);
        assert_eq!(o.tags(b10), 210);
        assert_eq!(o.attrs(nb + 2), 0);
        assert_eq!(o.attrs(u32::MAX), 0);
        assert_eq!(o.tags(u32::MAX), 0);
        let anc = |id: u32, a: u32| {
            let k = key(a);
            o.is_ancestor(id, &k, 0, k.len())
        };
        assert!(anc(nb, 10) && anc(nb, 3) && anc(nb, 5));
        assert!(!anc(nb, 21) && !anc(nb, 22) && !anc(nb + 1, 10));
        assert!(anc(b10, 3) && anc(b10, 5) && !anc(b10, 21));
        assert!(!anc(nb + 2, 10) && !anc(u32::MAX, 10));
        assert_eq!(o.large(), base.large());
        assert_eq!(overlaid_entity(&base, &ov, &key(22), 0, 12), Some(nb + 1));
    }

    #[test]
    fn rejection_rules_and_their_errors() {
        // 3 is an entity with parent 5; 5 is named only as a parent; 9 is an entity.
        let base = base_of(&[ent(3, &[5]), ent(9, &[])]);
        // rule 1
        let many: std::vec::Vec<Ent> = (0..17).map(|i| ent(100 + i, &[])).collect();
        assert_eq!(err(&base, &many), OverlayError::TooMany);
        assert!(prep(&base, &many[..16]).is_ok());
        assert_wf(&prep(&base, &many[..16]).unwrap());
        // rule 3
        assert_eq!(
            err(&base, &[ent(100, &[]), ent(101, &[]), ent(100, &[])]),
            OverlayError::DuplicateAdded(2)
        );
        // rule 4: 17 entries with duplicates, which `build_index` accepts
        let p17: std::vec::Vec<u32> = (0..17).map(|i| 200 + i % 3).collect();
        assert_eq!(
            err(&base, &[ent(100, &p17)]),
            OverlayError::TooManyParents(0)
        );
        assert!(build_index(flat(&[ent(100, &p17)])).is_ok());
        assert!(prep(&base, &[ent(100, &p17[..16])]).is_ok());
        // rule 5
        assert_eq!(
            err(&base, &[ent(100, &[]), ent(9, &[])]),
            OverlayError::InBase(1)
        );
        // rule 6: with a parent rejected, without accepted
        assert_eq!(err(&base, &[ent(5, &[9])]), OverlayError::NamedByBase(0));
        let ov = prep(&base, &[ent(5, &[])]).unwrap();
        assert_wf(&ov);
        assert_eq!(ov.find(&key(5), 0, 12), Some(0));
        // rule 7: 16 base parents with 5 ancestors each, 96 closed ancestors
        let mut es = std::vec::Vec::new();
        for i in 0..16u32 {
            let ps: std::vec::Vec<u32> = (0..5).map(|t| 1000 + 5 * i + t).collect();
            es.push(ent(300 + i, &ps));
        }
        let big = base_of(&es);
        let parents: std::vec::Vec<u32> = (0..16).map(|i| 300 + i).collect();
        assert_eq!(
            err(&big, &[ent(100, &parents)]),
            OverlayError::TooManyAncestors(0)
        );
        assert_eq!(
            err(&big, &[ent(100, &[]), ent(101, &parents)]),
            OverlayError::TooManyAncestors(1)
        );
        // 12 of the parents: 12 + 60 = 72 is still above 64; 10 of them: 60 is at the limit's side
        assert_eq!(
            err(&big, &[ent(100, &parents[..12])]),
            OverlayError::TooManyAncestors(0)
        );
        let ov = prep(&big, &[ent(100, &parents[..10])]).unwrap();
        assert_wf(&ov);
        assert_eq!(ov.ix.anc_start[1], 60);
        // 16 named-only parents each, two entities
        let ps64: std::vec::Vec<u32> = (0..16).map(|i| 400 + i).collect();
        let ps64b: std::vec::Vec<u32> = (0..16).map(|i| 420 + i).collect();
        let ov = prep(&big, &[ent(100, &ps64), ent(101, &ps64b)]).unwrap();
        assert_wf(&ov);
        assert_eq!(ov.ix.anc_start[2] - ov.ix.anc_start[1], 16);
        // rule 9: a parent that is an added entity, itself, earlier or later in the list
        assert_eq!(
            err(&base, &[ent(100, &[]), ent(101, &[100])]),
            OverlayError::ParentIsAdded(1)
        );
        assert_eq!(
            err(&base, &[ent(100, &[100])]),
            OverlayError::ParentIsAdded(0)
        );
        assert_eq!(
            err(&base, &[ent(100, &[9, 101]), ent(101, &[])]),
            OverlayError::ParentIsAdded(0)
        );
        // the same parents are accepted when the entity they name is not added
        assert!(prep(&base, &[ent(100, &[9, 101]), ent(102, &[])]).is_ok());
    }

    #[test]
    fn rule_order() {
        let base = base_of(&[ent(3, &[]), ent(9, &[5])]);
        // rule 1 before every rule of an entity
        let mut many: std::vec::Vec<Ent> = (0..17).map(|i| ent(100 + i, &[])).collect();
        many[0] = ent(3, &[]);
        assert_eq!(err(&base, &many), OverlayError::TooMany);
        // entity 0 violates rule 5, entity 1 rule 3: the earlier position wins
        assert_eq!(
            err(&base, &[ent(3, &[]), ent(100, &[]), ent(100, &[])]),
            OverlayError::InBase(0)
        );
        assert_eq!(
            err(&base, &[ent(100, &[]), ent(100, &[]), ent(3, &[])]),
            OverlayError::DuplicateAdded(1)
        );
        // one entity violates rules 3 and 4, then 4 and 5, then 5 and 6: the earlier rule wins
        let p17: std::vec::Vec<u32> = (0..17).map(|i| 200 + i).collect();
        assert_eq!(
            err(&base, &[ent(100, &[]), ent(100, &p17)]),
            OverlayError::DuplicateAdded(1)
        );
        assert_eq!(err(&base, &[ent(3, &p17)]), OverlayError::TooManyParents(0));
        assert_eq!(err(&base, &[ent(5, &p17)]), OverlayError::TooManyParents(0));
        assert_eq!(err(&base, &[ent(3, &[100])]), OverlayError::InBase(0));
        // a rule 7 error of entity 0 comes after rules 2 to 6 of entity 1
        let mut es = std::vec::Vec::new();
        for i in 0..16u32 {
            let ps: std::vec::Vec<u32> = (0..5).map(|t| 1000 + 5 * i + t).collect();
            es.push(ent(300 + i, &ps));
        }
        let big = base_of(&es);
        let parents: std::vec::Vec<u32> = (0..16).map(|i| 300 + i).collect();
        assert_eq!(
            err(&big, &[ent(100, &parents), ent(101, &[]), ent(101, &[])]),
            OverlayError::DuplicateAdded(2)
        );
        // rule 9 comes after rules 2 to 6 of the same entity, and before the rules of the next
        assert_eq!(err(&base, &[ent(5, &[5])]), OverlayError::NamedByBase(0));
        assert_eq!(err(&base, &[ent(3, &[3])]), OverlayError::InBase(0));
        let mut p17b = p17.clone();
        p17b[0] = 100;
        assert_eq!(
            err(&base, &[ent(100, &p17b)]),
            OverlayError::TooManyParents(0)
        );
        assert_eq!(
            err(&base, &[ent(100, &[3]), ent(3, &[])]),
            OverlayError::ParentIsAdded(0)
        );
    }

    #[test]
    fn short_key_guard() {
        // Phase 0 turns a short entity key into `Malformed`, so rule 2 is only reachable through
        // `validate`.
        let base = base_of(&[ent(3, &[])]);
        let mut fe = flat(&[ent(100, &[])]);
        fe.buf.truncate(7);
        fe.off[1] = 7;
        assert_eq!(validate(&base, &fe, 1), Err(OverlayError::ShortKey(0)));
        let mut sc = empty_kent();
        let mut ov = Overlay::default();
        assert_eq!(
            prepare_overlay(&base, &fe, &mut sc, &mut ov),
            Err(OverlayError::Malformed)
        );
    }

    #[test]
    fn malformed_fe() {
        let base = base_of(&[ent(3, &[])]);
        let good = flat(&[ent(100, &[5, 6]), ent(101, &[7])]);
        let run = |fe: &KEntities| {
            let mut sc = empty_kent();
            let mut ov = Overlay::default();
            prepare_overlay(&base, fe, &mut sc, &mut ov)
        };
        assert_eq!(run(&good), Ok(()));
        let mut fe = good.clone();
        fe.off.clear();
        assert_eq!(run(&fe), Err(OverlayError::Malformed), "off empty");
        let mut fe = good.clone();
        fe.off[2] = fe.off[1] + 7;
        assert_eq!(
            run(&fe),
            Err(OverlayError::Malformed),
            "item shorter than 8"
        );
        let mut fe = good.clone();
        fe.off[3] = fe.buf.len() as u32 + 1;
        assert_eq!(run(&fe), Err(OverlayError::Malformed), "item outside buf");
        let mut fe = good.clone();
        fe.off[4] = fe.off[3] - 1;
        assert_eq!(run(&fe), Err(OverlayError::Malformed), "offsets decrease");
        let mut fe = good.clone();
        fe.tags.pop();
        assert_eq!(run(&fe), Err(OverlayError::Malformed), "tags length");
        let mut fe = good.clone();
        fe.attrs.push(1);
        fe.tags.push(1);
        fe.pst.push(fe.pst[2]);
        fe.attrs.extend([1, 1, 1]);
        fe.tags.extend([1, 1, 1]);
        fe.pst.extend([fe.pst[2]; 3]);
        assert_eq!(
            run(&fe),
            Err(OverlayError::Malformed),
            "more entities than items"
        );
        let mut fe = good.clone();
        fe.pst.pop();
        assert_eq!(run(&fe), Err(OverlayError::Malformed), "pst length");
        let mut fe = good.clone();
        fe.pst[1] = fe.pst[2] + 1;
        assert_eq!(run(&fe), Err(OverlayError::Malformed), "pst decreases");
        let mut fe = good.clone();
        fe.pst[0] = 1;
        assert_eq!(
            run(&fe),
            Err(OverlayError::Malformed),
            "parents overlap the entities"
        );
        let mut fe = good.clone();
        fe.pst[2] = fe.off.len() as u32;
        assert_eq!(run(&fe), Err(OverlayError::Malformed), "pst past the items");
        // `ne = 0` with `pst = [0]` is the empty overlay
        let fe = flat(&[]);
        assert_eq!(run(&fe), Ok(()));
        let mut fe = flat(&[]);
        fe.pst[0] = 1;
        assert_eq!(
            run(&fe),
            Err(OverlayError::Malformed),
            "pst[0] past the items"
        );
    }

    /// `head` followed by zeros up to `n` bytes, from `vec!`, whose zeroed pages the host maps
    /// lazily.
    fn sparse(head: &[u8], n: usize) -> Vec<u8> {
        let mut v = vec![0u8; n];
        v[..head.len()].copy_from_slice(head);
        v
    }

    /// Rule 8, on a base index that only has the length of a huge `has_data` and on a key buffer
    /// of `u32::MAX` bytes; both are zeroed memory the host maps lazily.
    #[test]
    fn too_large() {
        let mut huge = SortedIndex::default();
        huge.has_data = vec![false; u32::MAX as usize - 1];
        assert_eq!(err(&huge, &[ent(100, &[])]), OverlayError::TooLarge);
        drop(huge);
        // `fe.buf` of 4 GiB - 1 bytes: more than `u32::MAX` bytes is `Malformed`, and the byte
        // counter of the closure starts at the length of `fe.buf`
        let base = base_of(&[ent(3, &[])]);
        let mut fe = flat(&[ent(100, &[5])]);
        let used = fe.buf.len();
        fe.buf = sparse(&fe.buf, u32::MAX as usize - 3);
        let mut sc = empty_kent();
        let mut ov = Overlay::default();
        assert_eq!(
            prepare_overlay(&base, &fe, &mut sc, &mut ov),
            Err(OverlayError::TooLarge)
        );
        fe.buf.truncate(used);
        assert_eq!(prepare_overlay(&base, &fe, &mut sc, &mut ov), Ok(()));
        let mut fe = flat(&[ent(100, &[5])]);
        fe.buf = sparse(&fe.buf, u32::MAX as usize + 1);
        assert_eq!(
            prepare_overlay(&base, &fe, &mut sc, &mut ov),
            Err(OverlayError::Malformed)
        );
    }

    /// Cycles, self-parents and forward references among the added entities all name an added
    /// entity as a parent, which rule 9 rejects.
    #[test]
    fn added_parents_are_rejected() {
        let base = base_of(&[ent(3, &[]), ent(10, &[3])]);
        // 100 -> 101 -> 102 -> 100 is a cycle
        let cycle = [ent(100, &[101]), ent(101, &[102]), ent(102, &[100, 10])];
        assert_eq!(err(&base, &cycle), OverlayError::ParentIsAdded(0));
        assert_eq!(err(&base, &cycle[1..]), OverlayError::ParentIsAdded(0));
        // a self-parent, a forward reference, a backward reference
        assert_eq!(
            err(&base, &[ent(103, &[103, 104])]),
            OverlayError::ParentIsAdded(0)
        );
        assert_eq!(
            err(&base, &[ent(103, &[104]), ent(104, &[])]),
            OverlayError::ParentIsAdded(0)
        );
        assert_eq!(
            err(&base, &[ent(104, &[]), ent(103, &[10, 104])]),
            OverlayError::ParentIsAdded(1)
        );
        // `build_index` accepts the cycle: this is a difference from `Store::new`
        let mut all = vec![ent(3, &[]), ent(10, &[3])];
        all.extend(cycle.iter().cloned());
        assert!(build_index(flat(&all)).is_ok());
    }

    /// A tiny xorshift generator, fixed seeds.
    struct Rng(u64);

    impl Rng {
        fn next(&mut self, n: u32) -> u32 {
            self.0 ^= self.0 >> 12;
            self.0 ^= self.0 << 25;
            self.0 ^= self.0 >> 27;
            ((self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) >> 33) % (n as u64)) as u32
        }
    }

    /// Random bases and random added sets: for every added entity and every other entity of the
    /// base, the overlay answers `entity`, `attrs`, `tags` and `is_ancestor` as the index
    /// `build_index` makes of the base and the added entities together.
    #[test]
    fn closure_against_build_index() {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        let mut accepted = 0;
        for round in 0..1500 {
            // base entities are 0..40 (some numbers), parents may be named-only numbers up to 60
            let nbase = rng.next(14);
            let mut used = BTreeSet::new();
            let mut base_es = std::vec::Vec::new();
            for _ in 0..nbase {
                let a = rng.next(40);
                if used.insert(a) {
                    let ps: std::vec::Vec<u32> = (0..rng.next(4)).map(|_| rng.next(60)).collect();
                    base_es.push((a, ps));
                }
            }
            let base = base_of(&base_es);
            let with_added = round % 5 == 4;
            let k = [0u32, 1, 2, 3, 5, 16][rng.next(6) as usize];
            let mut added = std::vec::Vec::new();
            let mut names = BTreeSet::new();
            while (added.len() as u32) < k {
                let a = 40 + rng.next(30);
                if !names.insert(a) {
                    continue;
                }
                added.push((a, std::vec::Vec::new()));
            }
            for e in added.iter_mut() {
                // parents: base entities, named-only numbers, added entities, unknown numbers
                let np = rng.next(5);
                let named_only = base
                    .find(&key(e.0), 0, 12)
                    .is_some_and(|i| !base.has_data[i as usize]);
                if !named_only {
                    e.1 = (0..np).map(|_| rng.next(75)).collect();
                    if !with_added {
                        e.1.retain(|p| !names.contains(p));
                    }
                }
            }
            // every fifth round leaves added entities among the parents: rule 9 rejects the first
            // entity that has one
            if with_added {
                let first = added
                    .iter()
                    .position(|e| e.1.iter().any(|p| names.contains(p)));
                match first {
                    Some(i) => {
                        assert_eq!(
                            prep(&base, &added).err(),
                            Some(OverlayError::ParentIsAdded(i as u32)),
                            "round {round}"
                        );
                        continue;
                    }
                    None => {}
                }
            }
            let ov = match prep(&base, &added) {
                Ok(ov) => ov,
                Err(e) => {
                    assert!(
                        matches!(e, OverlayError::TooManyAncestors(_)),
                        "round {round}: {e:?}"
                    );
                    continue;
                }
            };
            accepted += 1;
            assert_wf(&ov);
            let mut all = base_es.clone();
            all.extend(added.iter().cloned());
            let whole = build_index(flat(&all)).unwrap();
            let o = Overlaid {
                inner: &base,
                ov: &ov,
            };
            for a in 0..80 {
                let ka = key(a);
                let in_whole = whole.entity(0, &ka, 0, 12);
                let in_ov = o.entity(0, &ka, 0, 12);
                assert_eq!(
                    in_whole.is_some(),
                    in_ov.is_some(),
                    "round {round} entity {a}"
                );
                if let (Some(w), Some(i)) = (in_whole, in_ov) {
                    assert_eq!(whole.attrs(w), o.attrs(i));
                    assert_eq!(whole.tags(w), o.tags(i));
                    for b in 0..80 {
                        let kb = key(b);
                        assert_eq!(
                            whole.is_ancestor(w, &kb, 0, 12),
                            o.is_ancestor(i, &kb, 0, 12),
                            "round {round}: {b} ancestor of {a}"
                        );
                    }
                }
            }
        }
        assert!(accepted > 1000, "{accepted}");
    }

    /// `prepare_overlay` does not panic on corrupted inputs, and an overlay it returns is
    /// well-formed (xorshift64*, fixed seeds). The base is a checked index.
    #[test]
    fn arbitrary_inputs() {
        let mut rng = Rng(0x1234_5678_9ABC_DEF1);
        let base = base_of(&[ent(3, &[5]), ent(4, &[3]), ent(10, &[4, 12])]);
        let mut sc = empty_kent();
        let mut ov = Overlay::default();
        for _ in 0..4000 {
            let es: std::vec::Vec<Ent> = (0..rng.next(5))
                .map(|_| {
                    let a = rng.next(14) + 2;
                    (a, (0..rng.next(4)).map(|_| rng.next(14)).collect())
                })
                .collect();
            let mut fe = flat(&es);
            match rng.next(7) {
                0 if !fe.off.is_empty() => {
                    let i = rng.next(fe.off.len() as u32) as usize;
                    fe.off[i] = rng.next(fe.buf.len() as u32 + 20);
                }
                1 if !fe.pst.is_empty() => {
                    let i = rng.next(fe.pst.len() as u32) as usize;
                    fe.pst[i] = rng.next(fe.off.len() as u32 + 3);
                }
                2 => fe.attrs.push(7),
                3 if !fe.buf.is_empty() => {
                    let i = rng.next(fe.buf.len() as u32) as usize;
                    fe.buf[i] ^= 1 << rng.next(8);
                }
                4 if !fe.off.is_empty() => {
                    fe.off[0] = rng.next(30);
                }
                _ => {}
            }
            if prepare_overlay(&base, &fe, &mut sc, &mut ov).is_ok() {
                assert_wf(&ov);
            }
        }
    }

    /// The overlay and the scratch are reused between calls without a stale entry.
    #[test]
    fn reuse() {
        let base = base_of(&[ent(3, &[]), ent(10, &[3])]);
        let mut sc = empty_kent();
        let mut ov = Overlay::default();
        prepare_overlay(
            &base,
            &flat(&[ent(100, &[10]), ent(101, &[3])]),
            &mut sc,
            &mut ov,
        )
        .unwrap();
        prepare_overlay(&base, &flat(&[ent(102, &[])]), &mut sc, &mut ov).unwrap();
        assert_wf(&ov);
        assert_eq!(ov.k, 1);
        assert_eq!(ov.ix.has_data, vec![true]);
        assert_eq!(ov.find(&key(100), 0, 12), None);
        prepare_overlay(&base, &flat(&[]), &mut sc, &mut ov).unwrap();
        assert_wf(&ov);
        assert_eq!(ov.k, 0);
        assert_eq!(ov.ix.has_data.len(), 0);
    }
}
