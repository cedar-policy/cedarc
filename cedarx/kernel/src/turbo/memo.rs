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

//! Per-run memos of the entity and ancestor lookups, and the first-use slots of the principal
//! and the resource.
//!
//! The kernel reads its store through `&self` (`Entities`), so a memo cannot live in the
//! store: it is a `&mut` structure that the caller passes to these functions. Each function
//! returns `spec_entity` (`crate::index`) of the key bytes it is given, whether it answers from
//! the memo or by a search, so a hit returns what the lookup returns on that segment.
//!
//! What a slot may say. A slot holds the answer for an address `a` of the store segment or of
//! the request segment (`memoable`): those two segments do not change during a run, so the
//! answer, a function of the index and of the bytes at `a`, does not either. The literal and
//! working segments are not memoized. The working arena is cleared when an error is caught and
//! its addresses are reused, and the literals differ from one program to the next; a lookup of
//! an address of either goes to the search. Every slot carries the epoch of the run that wrote
//! it, and `begin` starts a new epoch, so after `begin` no slot is valid (`fresh`) and nothing
//! of an earlier run, with another request, store or index, is used.
//!
//! A run that makes few lookups of a kind gains nothing from a memo and pays for its misses,
//! so the first `LAZY` lookups of each kind in a run go to the search directly.

use alloc::vec::Vec;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use super::index::{anc_find, entity};
use crate::index::SortedIndex;
#[cfg(verus_keep_ghost)]
use crate::index::{spec_anc_find, spec_entity};
#[cfg(verus_keep_ghost)]
use crate::mem::{spec_off, spec_uid_len};

/// The number of slots of the entity table and of the ancestor table (direct-mapped: a
/// collision replaces the slot).
#[cfg_attr(verus_keep_ghost, verus_spec)]
const SLOTS: usize = 64;

/// The lookups of each kind in a run that go to the search directly.
#[cfg_attr(verus_keep_ghost, verus_spec)]
const LAZY: u32 = 3;

/// The answer of the entity lookup of the UID at an address, valid in the run `epoch`.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, Default))]
struct EntSlot {
    epoch: u32,
    uid: u32,
    val: Option<u32>,
}

/// The answer of the ancestor test of entity `id` and the UID at an address, valid in the run
/// `epoch`.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, Default))]
struct AncSlot {
    epoch: u32,
    id: u32,
    uid: u32,
    anc: bool,
}

/// The entity of the principal or of the resource: once `known`, the answer of the lookup of
/// the UID at `addr`.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, Default))]
pub struct VarSlot {
    addr: u32,
    known: bool,
    val: Option<u32>,
}

/// The memos of one thread, reused from run to run (`begin`).
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct Memo {
    epoch: u32,
    principal: VarSlot,
    resource: VarSlot,
    /// The entity and the ancestor lookups so far in the run, up to `LAZY`.
    seen_ent: u32,
    seen_anc: u32,
    /// The lookups answered from a slot since `begin` (saturating). It is read by the caller, which
    /// decides from it whether the memos pay; nothing in the proofs depends on it.
    hits: u32,
    /// Empty until the first lookup that uses them, then `SLOTS` long.
    ents: Vec<EntSlot>,
    ancs: Vec<AncSlot>,
}

#[cfg(not(verus_keep_ghost))]
impl Default for Memo {
    fn default() -> Self {
        new_memo()
    }
}

#[cfg(verus_keep_ghost)]
verus! {
/// The addresses a memo may answer for: those of the store segment (0) and of the request
/// segment (1).
pub open spec fn memoable(a: u32) -> bool {
    a >> 30u32 <= 1
}

/// The bytes of the segment of a memoable address.
pub open spec fn static_seg(st: Seq<u8>, rq: Seq<u8>, a: u32) -> Seq<u8> {
    if a >> 30u32 == 0 { st } else { rq }
}

/// The entity of the UID at the memoable address `a`, as `Entities::entity` of the index
/// returns it.
pub open spec fn spec_ent_at(ix: &SortedIndex, st: Seq<u8>, rq: Seq<u8>, a: u32) -> Option<u32> {
    let s = static_seg(st, rq, a);
    spec_entity(ix, s, spec_off(a) + 1, spec_uid_len(s, spec_off(a)))
}

/// Is the UID at the memoable address `a` an ancestor of entity `id`?
pub open spec fn spec_anc_at(ix: &SortedIndex, st: Seq<u8>, rq: Seq<u8>, id: u32, a: u32) -> bool {
    let s = static_seg(st, rq, a);
    spec_anc_find(ix, id, s, spec_off(a) + 1, spec_uid_len(s, spec_off(a)))
}

/// The conditions on a lookup of the UID at `a`: the key bytes are `s[o..o+n]` as `uid_key`
/// gives them, and for a memoable address `s` is its segment (`Entities::entity`: "the key
/// bytes are those of the UID at `a`").
pub open spec fn call_ok(st: Seq<u8>, rq: Seq<u8>, a: u32, s: Seq<u8>, o: usize, n: usize) -> bool {
    memoable(a) ==> (
        s == static_seg(st, rq, a)
        && o as int == spec_off(a) + 1
        && n as int == spec_uid_len(s, spec_off(a))
    )
}

impl Memo {
    /// The shape of the memo, whatever the index and the segments: the tables are empty or
    /// full, and no slot is from an epoch after the current one (so a slot written in an
    /// earlier epoch is never valid in this one).
    pub closed spec fn inv(&self) -> bool {
        self.epoch != 0
        && ((self.ents@.len() == 0 && self.ancs@.len() == 0)
            || (self.ents@.len() == SLOTS && self.ancs@.len() == SLOTS))
        && (forall|i: int| 0 <= i < self.ents@.len() ==> (#[trigger] self.ents@[i]).epoch <= self.epoch)
        && (forall|i: int| 0 <= i < self.ancs@.len() ==> (#[trigger] self.ancs@[i]).epoch <= self.epoch)
    }

    /// No slot is valid: no entry of the current epoch, and the two variables unknown.
    pub closed spec fn fresh(&self) -> bool {
        (forall|i: int| 0 <= i < self.ents@.len() ==> (#[trigger] self.ents@[i]).epoch != self.epoch)
        && (forall|i: int| 0 <= i < self.ancs@.len() ==> (#[trigger] self.ancs@[i]).epoch != self.epoch)
        && !self.principal.known
        && !self.resource.known
    }

    pub closed spec fn var_ok(v: VarSlot, ix: &SortedIndex, st: Seq<u8>, rq: Seq<u8>) -> bool {
        v.known ==> (memoable(v.addr) && v.val == spec_ent_at(ix, st, rq, v.addr))
    }

    /// Every valid slot holds the answer of the lookup on the index `ix` and the store and
    /// request segments `st` and `rq`.
    pub closed spec fn wf(&self, ix: &SortedIndex, st: Seq<u8>, rq: Seq<u8>) -> bool {
        self.inv()
        && Memo::var_ok(self.principal, ix, st, rq)
        && Memo::var_ok(self.resource, ix, st, rq)
        && (forall|i: int| 0 <= i < self.ents@.len() && (#[trigger] self.ents@[i]).epoch == self.epoch
            ==> memoable(self.ents@[i].uid)
                && self.ents@[i].val == spec_ent_at(ix, st, rq, self.ents@[i].uid))
        && (forall|i: int| 0 <= i < self.ancs@.len() && (#[trigger] self.ancs@[i]).epoch == self.epoch
            ==> memoable(self.ancs@[i].uid)
                && self.ancs@[i].anc == spec_anc_at(ix, st, rq, self.ancs@[i].id, self.ancs@[i].uid))
    }
}

/// After `begin`, the memo holds for any index and segments: it has no valid slot.
pub proof fn lemma_fresh_wf(m: &Memo, ix: &SortedIndex, st: Seq<u8>, rq: Seq<u8>)
    requires m.inv(), m.fresh(),
    ensures m.wf(ix, st, rq),
{
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (a >> 30u32 <= 1)
))]
#[inline(always)]
fn memoable_addr(a: u32) -> bool {
    a >> 30 <= 1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r < SLOTS
))]
#[inline(always)]
fn slot_index(a: u32) -> usize {
    ((a ^ (a >> 7) ^ (a >> 15)) as usize) % SLOTS
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r < SLOTS
))]
#[inline(always)]
fn anc_slot_index(id: u32, a: u32) -> usize {
    ((id ^ (id >> 5) ^ a ^ (a >> 7) ^ (a >> 15)) as usize) % SLOTS
}

/// A memo with no valid slot.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.inv(), r.fresh()
))]
pub fn new_memo() -> Memo {
    let none = VarSlot {
        addr: 0,
        known: false,
        val: None,
    };
    Memo {
        epoch: 1,
        principal: none,
        resource: none,
        seen_ent: 0,
        seen_anc: 0,
        hits: 0,
        ents: Vec::new(),
        ancs: Vec::new(),
    }
}

impl Memo {
    /// Start a run whose principal and resource are the UIDs at the addresses `principal` and
    /// `resource`: no entry of an earlier run is valid.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).inv()
        ensures final(self).inv(), final(self).fresh()
    ))]
    pub fn begin(&mut self, principal: u32, resource: u32) {
        self.principal = VarSlot {
            addr: principal,
            known: false,
            val: None,
        };
        self.resource = VarSlot {
            addr: resource,
            known: false,
            val: None,
        };
        self.seen_ent = 0;
        self.seen_anc = 0;
        self.hits = 0;
        if self.epoch == u32::MAX {
            // Every slot is of an earlier epoch, and the next one would match epoch 0.
            self.ents.clear();
            self.ancs.clear();
            self.epoch = 1;
        } else {
            self.epoch += 1;
        }
    }

    /// The number of lookups since `begin` that a slot answered.
    #[inline(always)]
    pub fn hits(&self) -> u32 {
        self.hits
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).inv(),
        ensures final(self).inv(),
            final(self).epoch == old(self).epoch,
            final(self).principal == old(self).principal,
            final(self).resource == old(self).resource,
            final(self).ents == old(self).ents,
            final(self).ancs == old(self).ancs,
    ))]
    #[inline(always)]
    fn hit(&mut self) {
        if self.hits < u32::MAX {
            self.hits += 1;
        }
    }

    /// Allocate the tables, with no valid slot (every slot has epoch 0, which is not an epoch
    /// of a run).
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).ents@.len() == 0, old(self).ancs@.len() == 0
        ensures
            final(self).epoch == old(self).epoch,
            final(self).principal == old(self).principal,
            final(self).resource == old(self).resource,
            final(self).ents@.len() == SLOTS, final(self).ancs@.len() == SLOTS,
            forall|i: int| 0 <= i < SLOTS ==> (#[trigger] final(self).ents@[i]).epoch == 0,
            forall|i: int| 0 <= i < SLOTS ==> (#[trigger] final(self).ancs@[i]).epoch == 0,
    ))]
    #[cold]
    #[inline(never)]
    fn alloc(&mut self) {
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= SLOTS, self.ents@.len() == i,
                forall|j: int| 0 <= j < i ==> (#[trigger] self.ents@[j]).epoch == 0,
                self.epoch == old(self).epoch, self.principal == old(self).principal,
                self.resource == old(self).resource, self.ancs@.len() == 0,
            decreases SLOTS - i
        ))]
        while i < SLOTS {
            self.ents.push(EntSlot {
                epoch: 0,
                uid: 0,
                val: None,
            });
            i += 1;
        }
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= SLOTS, self.ancs@.len() == i,
                forall|j: int| 0 <= j < i ==> (#[trigger] self.ancs@[j]).epoch == 0,
                forall|j: int| 0 <= j < SLOTS ==> (#[trigger] self.ents@[j]).epoch == 0,
                self.ents@.len() == SLOTS,
                self.epoch == old(self).epoch, self.principal == old(self).principal,
                self.resource == old(self).resource,
            decreases SLOTS - i
        ))]
        while i < SLOTS {
            self.ancs.push(AncSlot {
                epoch: 0,
                id: 0,
                uid: 0,
                anc: false,
            });
            i += 1;
        }
    }

    /// `Entities::entity` of the index `ix` for the UID at `a`, whose key bytes are
    /// `s[o..o+n]`. Returns `spec_entity` of those bytes, from a slot or by a search, and
    /// keeps the memo valid.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).wf(ix, st@, rq@), call_ok(st@, rq@, a, s@, o, n)
        ensures final(self).wf(ix, st@, rq@),
            r == spec_entity(ix, s@, o as int, n as int)
    ))]
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    #[inline]
    pub fn entity(
        &mut self,
        ix: &SortedIndex,
        st: &Vec<u8>,
        rq: &Vec<u8>,
        a: u32,
        s: &Vec<u8>,
        o: usize,
        n: usize,
    ) -> Option<u32> {
        let m = memoable_addr(a);
        if self.principal.addr == a {
            if self.principal.known {
                self.hit();
                return self.principal.val;
            }
            let v = entity(ix, s, o, n);
            if m {
                self.principal.known = true;
                self.principal.val = v;
            }
            return v;
        }
        if self.resource.addr == a {
            if self.resource.known {
                self.hit();
                return self.resource.val;
            }
            let v = entity(ix, s, o, n);
            if m {
                self.resource.known = true;
                self.resource.val = v;
            }
            return v;
        }
        if self.seen_ent < LAZY {
            self.seen_ent += 1;
            return entity(ix, s, o, n);
        }
        self.entity_table(ix, st, rq, a, s, o, n)
    }

    /// The entity lookup of a UID that is neither the principal nor the resource, once the
    /// first `LAZY` lookups of the run are past: from the table or by a search. Kept out of
    /// line so that the code of the first lookups of a run, which is most of the runs of a
    /// small policy set, does not save and restore the registers of the table code.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).wf(ix, st@, rq@), call_ok(st@, rq@, a, s@, o, n)
        ensures final(self).wf(ix, st@, rq@),
            r == spec_entity(ix, s@, o as int, n as int)
    ))]
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    #[inline(never)]
    fn entity_table(
        &mut self,
        ix: &SortedIndex,
        st: &Vec<u8>,
        rq: &Vec<u8>,
        a: u32,
        s: &Vec<u8>,
        o: usize,
        n: usize,
    ) -> Option<u32> {
        if !memoable_addr(a) {
            return entity(ix, s, o, n);
        }
        if self.ents.len() == 0 {
            self.alloc();
        }
        let i = slot_index(a);
        let sl = self.ents[i];
        if sl.epoch == self.epoch && sl.uid == a {
            self.hit();
            return sl.val;
        }
        let v = entity(ix, s, o, n);
        self.ents[i] = EntSlot {
            epoch: self.epoch,
            uid: a,
            val: v,
        };
        v
    }

    /// `Entities::is_ancestor` of the index `ix` for entity `id` and the UID at `a`, whose key
    /// bytes are `s[o..o+n]`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).wf(ix, st@, rq@), call_ok(st@, rq@, a, s@, o, n)
        ensures final(self).wf(ix, st@, rq@),
            r == spec_anc_find(ix, id, s@, o as int, n as int)
    ))]
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    #[inline]
    pub fn is_ancestor(
        &mut self,
        ix: &SortedIndex,
        st: &Vec<u8>,
        rq: &Vec<u8>,
        id: u32,
        a: u32,
        s: &Vec<u8>,
        o: usize,
        n: usize,
    ) -> bool {
        if self.seen_anc < LAZY {
            self.seen_anc += 1;
            return anc_find(ix, id, s, o, n);
        }
        self.anc_table(ix, st, rq, id, a, s, o, n)
    }

    /// The ancestor test once the first `LAZY` of the run are past, from the table or by a
    /// search. Out of line for the reason of `entity_table`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).wf(ix, st@, rq@), call_ok(st@, rq@, a, s@, o, n)
        ensures final(self).wf(ix, st@, rq@),
            r == spec_anc_find(ix, id, s@, o as int, n as int)
    ))]
    #[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
    #[inline(never)]
    fn anc_table(
        &mut self,
        ix: &SortedIndex,
        st: &Vec<u8>,
        rq: &Vec<u8>,
        id: u32,
        a: u32,
        s: &Vec<u8>,
        o: usize,
        n: usize,
    ) -> bool {
        if !memoable_addr(a) {
            return anc_find(ix, id, s, o, n);
        }
        if self.ancs.len() == 0 {
            self.alloc();
        }
        let i = anc_slot_index(id, a);
        let sl = self.ancs[i];
        if sl.epoch == self.epoch && sl.uid == a && sl.id == id {
            self.hit();
            return sl.anc;
        }
        let v = anc_find(ix, id, s, o, n);
        self.ancs[i] = AncSlot {
            epoch: self.epoch,
            id,
            uid: a,
            anc: v,
        };
        v
    }
}
