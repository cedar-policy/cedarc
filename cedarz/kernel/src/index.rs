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

//! The index of the tables: a multimap from hashes to ids, the one interface
//! between the shared VM and its instances (docs/symbolic-vm-design.md §12).
//!
//! The VM hashes a node (or a UID's key bytes), asks the index for the ids
//! added with that hash, and compares the candidates itself. So the index
//! needs no property of the hash, and its spec is about data only: `find`
//! returns the ids added with `h`, in the order they were added, and `add`
//! appends one. The Lean statement of the same spec is
//! `verif/CedarzProofs/IndexSpec.lean`, clause by clause with the same names
//! (`find`, `add`).

use std::vec::Vec;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
/// The ids added with `h` (empty if none).
pub open spec fn bucket(m: Map<u64, Seq<u32>>, h: u64) -> Seq<u32> {
    if m.contains_key(h) { m[h] } else { Seq::empty() }
}
}

/// A multimap from hashes to ids.
pub trait Index {
    #[cfg(verus_keep_ghost)]
    verus! {
        /// The ids added with each hash, in the order they were added.
        open spec fn view(&self) -> Map<u64, Seq<u32>> { arbitrary() }
    }

    /// The ids added with hash `h`; `None` if there are none.
    /// Spec clause `find` (Lean: `IndexSpec.find`).
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            match r {
                Some(v) => v@ == bucket(self.view(), h) && v@.len() > 0,
                None => bucket(self.view(), h).len() == 0,
            }
    ))]
    fn find(&self, h: u64) -> Option<&Vec<u32>>;

    /// Add `id` with hash `h`, after the ids already there.
    /// Spec clause `add` (Lean: `IndexSpec.add`).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            final(self).view() == old(self).view().insert(h, bucket(old(self).view(), h).push(id))
    ))]
    fn add(&mut self, h: u64, id: u32);
}

/// An association list, scanned linearly: the index of the model M.
#[derive(Clone)]
pub struct SimpleIndex {
    pub m: Vec<(u64, Vec<u32>)>,
}

#[cfg(verus_keep_ghost)]
verus! {
/// The map of an association list: the first entry of a key wins.
pub open spec fn alist(m: Seq<(u64, Vec<u32>)>) -> Map<u64, Seq<u32>>
    decreases m.len()
{
    if m.len() == 0 {
        Map::empty()
    } else {
        alist(m.drop_first()).insert(m[0].0, m[0].1@)
    }
}

/// `i` is the first entry with key `h`.
pub open spec fn first_at(m: Seq<(u64, Vec<u32>)>, i: int, h: u64) -> bool {
    0 <= i < m.len() && m[i].0 == h && forall|j: int| 0 <= j < i ==> #[trigger] m[j].0 != h
}

pub proof fn lemma_alist_first(m: Seq<(u64, Vec<u32>)>, i: int, h: u64)
    requires first_at(m, i, h),
    ensures alist(m).contains_key(h), alist(m)[h] == m[i].1@,
    decreases m.len()
{
    if i > 0 {
        let r = m.drop_first();
        assert forall|j: int| 0 <= j < i - 1 implies #[trigger] r[j].0 != h by {
            assert(r[j] == m[j + 1]);
        }
        assert(r[i - 1] == m[i]);
        lemma_alist_first(r, i - 1, h);
        assert(m[0].0 != h);
    }
}

pub proof fn lemma_alist_absent(m: Seq<(u64, Vec<u32>)>, h: u64)
    requires forall|i: int| 0 <= i < m.len() ==> #[trigger] m[i].0 != h,
    ensures !alist(m).contains_key(h),
    decreases m.len()
{
    if m.len() > 0 {
        let r = m.drop_first();
        assert forall|i: int| 0 <= i < r.len() implies #[trigger] r[i].0 != h by {
            assert(r[i] == m[i + 1]);
        }
        lemma_alist_absent(r, h);
    }
}

/// Replacing the first entry of `h` replaces the value of `h`.
pub proof fn lemma_alist_update(m: Seq<(u64, Vec<u32>)>, i: int, h: u64, v: Seq<u32>, w: Vec<u32>)
    requires first_at(m, i, h), w@ == v,
    ensures alist(m.update(i, (h, w))) == alist(m).insert(h, v),
    decreases m.len()
{
    let m2 = m.update(i, (h, w));
    if i == 0 {
        assert(m2.drop_first() =~= m.drop_first());
        assert(alist(m2) =~= alist(m).insert(h, v));
    } else {
        let r = m.drop_first();
        assert forall|j: int| 0 <= j < i - 1 implies #[trigger] r[j].0 != h by {
            assert(r[j] == m[j + 1]);
        }
        assert(r[i - 1] == m[i]);
        lemma_alist_update(r, i - 1, h, v, w);
        assert(m2.drop_first() =~= r.update(i - 1, (h, w)));
        assert(m[0].0 != h);
        assert(alist(m2) =~= alist(m).insert(h, v));
    }
}

/// Appending an entry for an absent key adds it.
pub proof fn lemma_alist_push(m: Seq<(u64, Vec<u32>)>, h: u64, w: Vec<u32>)
    requires forall|i: int| 0 <= i < m.len() ==> #[trigger] m[i].0 != h,
    ensures alist(m.push((h, w))) == alist(m).insert(h, w@),
    decreases m.len()
{
    let m2 = m.push((h, w));
    if m.len() == 0 {
        assert(m2.drop_first() =~= Seq::<(u64, Vec<u32>)>::empty());
        assert(m2[0] == (h, w));
        assert(alist(m2.drop_first()) == Map::<u64, Seq<u32>>::empty());
        assert(alist(m) == Map::<u64, Seq<u32>>::empty());
        assert(alist(m2) =~= alist(m).insert(h, w@));
    } else {
        let r = m.drop_first();
        assert forall|i: int| 0 <= i < r.len() implies #[trigger] r[i].0 != h by {
            assert(r[i] == m[i + 1]);
        }
        lemma_alist_push(r, h, w);
        assert(m2.drop_first() =~= r.push((h, w)));
        assert(m[0].0 != h);
        assert(alist(m2) =~= alist(m).insert(h, w@));
    }
}
}

/// The position of `h` in `m`, or `m.len()`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r <= m.len(),
        r < m.len() ==> m[r as int].0 == h,
        forall|j: int| 0 <= j < r ==> #[trigger] m[j].0 != h,
        r == m.len() ==> forall|i: int| 0 <= i < m.len() ==> #[trigger] m[i].0 != h,
))]
fn pos(m: &Vec<(u64, Vec<u32>)>, h: u64) -> usize {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= m.len(), forall|j: int| 0 <= j < i ==> #[trigger] m[j].0 != h,
        decreases m.len() - i
    ))]
    while i < m.len() {
        if m[i].0 == h {
            return i;
        }
        i += 1;
    }
    m.len()
}

impl SimpleIndex {
    pub fn empty() -> SimpleIndex {
        SimpleIndex { m: Vec::new() }
    }
}

impl Index for SimpleIndex {
    #[cfg(verus_keep_ghost)]
    verus! {
        open spec fn view(&self) -> Map<u64, Seq<u32>> { alist(self.m@) }
    }

    fn find(&self, h: u64) -> Option<&Vec<u32>> {
        let i = pos(&self.m, h);
        proof! {
            if i < self.m.len() {
                lemma_alist_first(self.m@, i as int, h);
            } else {
                lemma_alist_absent(self.m@, h);
            }
        }
        if i < self.m.len() && self.m[i].1.len() > 0 {
            Some(&self.m[i].1)
        } else {
            None
        }
    }

    fn add(&mut self, h: u64, id: u32) {
        let i = pos(&self.m, h);
        if i < self.m.len() {
            proof! {
                lemma_alist_first(old(self).m@, i as int, h);
            }
            let mut v = self.m[i].1.clone();
            proof! {
                assert(v@ =~= old(self).m@[i as int].1@);
            }
            v.push(id);
            self.m[i] = (h, v);
            proof! {
                lemma_alist_update(old(self).m@, i as int, h, bucket(old(self).view(), h).push(id), v);
                assert(self.m@ == old(self).m@.update(i as int, (h, v)));
            }
        } else {
            proof! {
                lemma_alist_absent(old(self).m@, h);
            }
            let mut v = Vec::new();
            v.push(id);
            proof! {
                assert(v@ =~= bucket(old(self).view(), h).push(id));
            }
            self.m.push((h, v));
            proof! {
                lemma_alist_push(old(self).m@, h, v);
            }
        }
    }
}

/// A `HashMap` from hashes to buckets: the index of the fast VM F.
#[derive(Clone)]
pub struct FastIndex {
    pub map: std::collections::HashMap<u64, Vec<u32>>,
}

impl FastIndex {
    pub fn empty() -> FastIndex {
        FastIndex {
            map: std::collections::HashMap::new(),
        }
    }
}

impl Index for FastIndex {
    #[cfg(verus_keep_ghost)]
    verus! {
        open spec fn view(&self) -> Map<u64, Seq<u32>> {
            self.map@.map_values(|v: Vec<u32>| v@)
        }
    }

    fn find(&self, h: u64) -> Option<&Vec<u32>> {
        proof! {
            broadcast use vstd::std_specs::hash::group_hash_axioms;
        }
        match self.map.get(&h) {
            Some(v) => {
                if v.len() > 0 {
                    Some(v)
                } else {
                    None
                }
            }
            None => None,
        }
    }

    fn add(&mut self, h: u64, id: u32) {
        proof! {
            broadcast use vstd::std_specs::hash::group_hash_axioms;
        }
        let mut b = match self.map.remove(&h) {
            Some(b) => b,
            None => Vec::new(),
        };
        proof! {
            assert(b@ =~= bucket(old(self).view(), h));
        }
        b.push(id);
        self.map.insert(h, b);
        proof! {
            assert(self.view() =~= old(self).view().insert(h, bucket(old(self).view(), h).push(id)));
        }
    }
}
