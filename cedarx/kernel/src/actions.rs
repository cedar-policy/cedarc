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

//! The schema's action entities as a fallback of a store: [`WithActions`] answers a lookup that
//! misses `inner` from the action table of the compiled schema. A schema action is an entity
//! with no attributes, no tags, and the schema's ancestors (cedar-policy adds them so when it
//! reads entities with a schema; cedar-spec's `actionSchemaEntryToEntityData`), so the VM run on
//! `WithActions` over a store sees the store with the schema's actions that it lacks added,
//! without these being in the store. A UID that is neither in `inner` nor a schema action stays
//! a miss.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use alloc::vec::Vec;

use crate::build_index::{IndexError, KEntities, build_index};
use crate::decode::push_bytes;
use crate::exec::{Entities, Vars};
use crate::index::SortedIndex;
use crate::mem::{SEG_REQUEST, SEG_SHIFT, TAG_UID, off, tag_at, uid_key};
#[cfg(verus_keep_ghost)]
use crate::mem::{spec_off, spec_uid_len};
use crate::pack::{PValue, PackError, pack_record_in};
use crate::schema::{KSchema, Span, find_action_sorted, key_in};
#[cfg(verus_keep_ghost)]
use crate::schema::{spec_key_in, spec_key_is};
#[cfg(verus_keep_ghost)]
use crate::slice::hier_var_ok;
use crate::slice::{Pin, SliceFix, hier_var_matches};

/// The store `inner` with the actions of `ks` that it lacks. The ids of `inner` are below
/// `nbase`; the action at position `x` of `ks.acts` has the id `nbase + x`. `empty` is the
/// address of a record with no fields, which is the attribute and tag record of every action
/// answered from the table. The caller guarantees both.
pub struct WithActions<'a, E: Entities> {
    pub inner: &'a E,
    pub ks: &'a KSchema,
    pub nbase: u32,
    pub empty: u32,
}

impl<'a, E: Entities> Entities for WithActions<'a, E> {
    /// `inner` is searched first: an action entity of the store is answered from the store,
    /// which the schema check holds to the schema's ancestors and to empty records.
    #[allow(clippy::question_mark)]
    #[inline]
    fn entity(&self, a: u32, s: &Vec<u8>, o: usize, n: usize) -> Option<u32> {
        match self.inner.entity(a, s, o, n) {
            Some(id) => Some(id),
            None => table_id(self.ks, self.nbase, s, o, n),
        }
    }

    #[inline]
    fn attrs(&self, id: u32) -> u32 {
        if id < self.nbase {
            self.inner.attrs(id)
        } else {
            self.empty
        }
    }

    #[inline]
    fn tags(&self, id: u32) -> u32 {
        if id < self.nbase {
            self.inner.tags(id)
        } else {
            self.empty
        }
    }

    #[inline]
    fn is_ancestor(&self, id: u32, s: &Vec<u8>, o: usize, n: usize) -> bool {
        if id < self.nbase {
            self.inner.is_ancestor(id, s, o, n)
        } else {
            let x = (id - self.nbase) as usize;
            x < self.ks.acts.len() && key_in(s, o, n, &self.ks.bytes, &self.ks.acts[x].ancestors)
        }
    }

    #[inline]
    fn large(&self) -> bool {
        self.inner.large()
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// Each UID at the addresses `pinned` of `rq0` is one of the spans `ancs` of `bf` (`pinned_in`).
pub open spec fn pins_in(bf: Seq<u8>, rq0: Seq<u8>, pinned: Seq<u32>, ancs: Seq<Span>) -> bool {
    forall|j: int| 0 <= j < pinned.len() ==> #[trigger] spec_key_in(
        rq0, spec_off(pinned[j]) + 1, spec_uid_len(rq0, spec_off(pinned[j])), bf, ancs,
    )
}

/// The UID at address `a` of `rq` has exactly the ancestors `pinned` (UIDs in `rq0`) in the index
/// (`slice::hier_var_ok`), or it is the action at some position `x` of `ks`, with as many
/// ancestors as `pinned` and each pinned UID among them.
pub open spec fn checked_var_ok(
    ks: &KSchema, ix: &SortedIndex, rq0: Seq<u8>, pinned: Seq<u32>, rq: Seq<u8>, a: u32,
) -> bool {
    ||| hier_var_ok(ix, rq0, pinned, rq, a)
    ||| exists|x: int| 0 <= x < ks.acts.len() && #[trigger] spec_key_is(
            rq, spec_off(a) + 1, spec_uid_len(rq, spec_off(a)), ks.bytes@, ks.acts@[x].key,
        ) && ks.acts@[x].ancestors.len() == pinned.len()
            && pins_in(ks.bytes@, rq0, pinned, ks.acts@[x].ancestors@)
}

} // verus!

/// `slice::slice_hier_matches` on the hierarchy `WithActions` over the index `ix` answers on a
/// checked store: 0 if, for every fixed variable of `fx`, the entity of the request `rq`
/// (variable addresses `vars`) has exactly the ancestors that `pin` lists, otherwise 1, 2 or 3
/// for the first fixed variable that differs, in the order principal, action, resource. A UID
/// that is an action of the schema has its schema ancestors, which are those of the store's
/// entity when the store has it (`check_entities`); any other UID has its ancestors in `ix`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r <= 3,
        r == 0 ==> (fx.principal ==> checked_var_ok(ks, ix, rq0@, pin.principal@, rq@, vars.principal)),
        r == 0 ==> (fx.action ==> checked_var_ok(ks, ix, rq0@, pin.action@, rq@, vars.action)),
        r == 0 ==> (fx.resource ==> checked_var_ok(ks, ix, rq0@, pin.resource@, rq@, vars.resource)),
))]
pub fn checked_hier_matches(
    ks: &KSchema,
    ix: &SortedIndex,
    rq0: &Vec<u8>,
    pin: &Pin,
    rq: &Vec<u8>,
    vars: &Vars,
    fx: &SliceFix,
) -> u8 {
    if fx.principal && !var_hier_matches(ks, ix, rq0, &pin.principal, rq, vars.principal) {
        1
    } else if fx.action && !var_hier_matches(ks, ix, rq0, &pin.action, rq, vars.action) {
        2
    } else if fx.resource && !var_hier_matches(ks, ix, rq0, &pin.resource, rq, vars.resource) {
        3
    } else {
        0
    }
}

/// The id `nbase + x` of the action at position `x` of `ks` whose key is `s[o..o+n]`, if there is
/// one and the id fits in a `u32`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r matches Some(id) ==> nbase <= id && id - nbase < ks.acts.len()
        && spec_key_is(s@, o as int, n as int, ks.bytes@, ks.acts@[id - nbase].key)
))]
#[inline(always)]
fn table_id(ks: &KSchema, nbase: u32, s: &Vec<u8>, o: usize, n: usize) -> Option<u32> {
    match find_action_sorted(ks, s, o, n) {
        Some(x) => {
            if (nbase as usize) < (u32::MAX as usize) && x < (u32::MAX as usize) - (nbase as usize)
            {
                Some(nbase + x as u32)
            } else {
                None
            }
        }
        None => None,
    }
}

/// Does the UID at address `a` of `rq` have exactly the ancestors `pinned` (addresses in `rq0`)?
/// An action of `ks`, found by bisection (`find_action_sorted`), is compared with its ancestors
/// in the schema, each pinned UID searched in the action's ancestor list; any other UID with its
/// ancestors in `ix` (`slice::hier_var_matches`).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r ==> checked_var_ok(ks, ix, rq0@, pinned@, rq@, a),
))]
fn var_hier_matches(
    ks: &KSchema,
    ix: &SortedIndex,
    rq0: &Vec<u8>,
    pinned: &Vec<u32>,
    rq: &Vec<u8>,
    a: u32,
) -> bool {
    // A UID in the request segment, as `slice::var_is_uid` tests it.
    if (a >> SEG_SHIFT) != SEG_REQUEST || tag_at(rq, off(a)) != TAG_UID {
        return false;
    }
    let (k, n) = uid_key(rq, off(a));
    match find_action_sorted(ks, rq, k, n) {
        None => hier_var_matches(ix, rq0, pinned, rq, a),
        Some(x) => {
            let ancs = &ks.acts[x].ancestors;
            ancs.len() == pinned.len() && pinned_in(&ks.bytes, rq0, pinned, ancs)
        }
    }
}

/// Every pinned UID (addresses in `rq0`) is one of the spans `ancs` of `bf`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r ==> pins_in(bf@, rq0@, pinned@, ancs@),
))]
fn pinned_in(bf: &Vec<u8>, rq0: &Vec<u8>, pinned: &Vec<u32>, ancs: &Vec<Span>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= pinned.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] spec_key_in(
                rq0@, spec_off(pinned@[j]) + 1, spec_uid_len(rq0@, spec_off(pinned@[j])), bf@, ancs@,
            ),
        decreases pinned.len() - i
    ))]
    while i < pinned.len() {
        let (kk, nn) = uid_key(rq0, off(pinned[i]));
        if !key_in(rq0, kk, nn, bf, ancs) {
            return false;
        }
        i += 1;
    }
    true
}

/// Why [`add_parent_actions`] failed.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum AddError {
    /// The empty record does not fit in the store segment.
    Pack(PackError),
    /// `build_index` failed, or a range of `ix` is not in its vector ([`IndexError::Invalid`]).
    Index(IndexError),
}

/// Packs a record with no fields at the end of the store segment `bf`, and adds to the store of
/// the index `ix` the schema actions that it names as parents and lacks: the entries of `ix`
/// without data whose key is an action of `ks`, each with the empty record as attributes and
/// tags and its schema ancestors as parents. Returns the index of the store and the address of
/// the empty record; the index is `ix` if no such action exists, otherwise `build_index` on the
/// entities of `ix` (each with its ancestors as parents) followed by the added actions.
pub fn add_parent_actions(
    ks: &KSchema,
    bf: &mut Vec<u8>,
    ix: SortedIndex,
) -> Result<(SortedIndex, u32), AddError> {
    let fs: Vec<(Vec<u8>, PValue)> = Vec::new();
    let mut st: Vec<u32> = Vec::new();
    let empty = match pack_record_in(bf, 0, &fs, 0, &mut st) {
        Ok(a) => a,
        Err(e) => return Err(AddError::Pack(e)),
    };
    let found = parent_actions(ks, &ix);
    if found.len() == 0 {
        return Ok((ix, empty));
    }
    match parent_entities(ks, &ix, &found, empty) {
        Ok(fe) => match build_index(fe) {
            Ok(ix2) => Ok((ix2, empty)),
            Err(e) => Err(AddError::Index(e)),
        },
        Err(e) => Err(AddError::Index(e)),
    }
}

/// Returns the positions in `ks.acts` of the actions whose keys are entries of `ix` without
/// data, in index order.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures forall|j: int| 0 <= j < r.len() ==> #[trigger] r@[j] < ks.acts.len()
))]
fn parent_actions(ks: &KSchema, ix: &SortedIndex) -> Vec<usize> {
    let mut found: Vec<usize> = Vec::new();
    let n = ix.has_data.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            n == ix.has_data.len(),
            forall|j: int| 0 <= j < found.len() ==> #[trigger] found@[j] < ks.acts.len(),
        decreases n - i
    ))]
    while i < n {
        if !ix.has_data[i] {
            let (o, l) = ix.key(i);
            match find_action_sorted(ks, &ix.keys, o, l) {
                Some(x) => found.push(x),
                None => {}
            }
        }
        i += 1;
    }
    found
}

/// Builds the `KEntities` of the entities of `ix` with data, in index order, each with its
/// ancestors in `ix` as parents, followed by the actions at the positions `found` of `ks`, each
/// with the record `empty` as attributes and tags and its schema ancestors as parents.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires forall|j: int| 0 <= j < found.len() ==> #[trigger] found@[j] < ks.acts.len()
))]
fn parent_entities(
    ks: &KSchema,
    ix: &SortedIndex,
    found: &Vec<usize>,
    empty: u32,
) -> Result<KEntities, IndexError> {
    let mut buf: Vec<u8> = Vec::new();
    let mut off: Vec<u32> = Vec::new();
    off.push(0);
    let mut attrs: Vec<u32> = Vec::new();
    let mut tags: Vec<u32> = Vec::new();
    entity_keys(ix, &mut buf, &mut off, &mut attrs, &mut tags)?;
    action_keys(ks, found, empty, &mut buf, &mut off, &mut attrs, &mut tags)?;
    let mut pst: Vec<u32> = Vec::new();
    push_run(&off, &mut pst)?;
    entity_parents(ix, &mut buf, &mut off, &mut pst)?;
    action_parents(ks, found, &mut buf, &mut off, &mut pst)?;
    Ok(KEntities {
        buf,
        off,
        pst,
        attrs,
        tags,
    })
}

/// Appends the item `src[o..o+n]` to `buf` and its end offset to `off`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures final(off).len() >= old(off).len()
))]
fn push_item(
    buf: &mut Vec<u8>,
    off: &mut Vec<u32>,
    src: &Vec<u8>,
    o: usize,
    n: usize,
) -> Result<(), IndexError> {
    if o > src.len() || n > src.len() - o {
        return Err(IndexError::Invalid);
    }
    push_bytes(buf, src, o, n);
    if buf.len() > u32::MAX as usize {
        return Err(IndexError::TooLarge);
    }
    off.push(buf.len() as u32);
    Ok(())
}

/// Appends the number of items so far to `pst`, which ends a parent run.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires off.len() >= 1
))]
fn push_run(off: &Vec<u32>, pst: &mut Vec<u32>) -> Result<(), IndexError> {
    if off.len() - 1 > u32::MAX as usize {
        return Err(IndexError::TooLarge);
    }
    pst.push((off.len() - 1) as u32);
    Ok(())
}

/// Appends the keys of the entities of `ix` with data to `buf` and `off`, and their attribute
/// and tag addresses to `attrs` and `tags`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures final(off).len() >= old(off).len()
))]
fn entity_keys(
    ix: &SortedIndex,
    buf: &mut Vec<u8>,
    off: &mut Vec<u32>,
    attrs: &mut Vec<u32>,
    tags: &mut Vec<u32>,
) -> Result<(), IndexError> {
    let n = ix.has_data.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, n == ix.has_data.len(), off.len() >= old(off).len(),
        decreases n - i
    ))]
    while i < n {
        if ix.has_data[i] {
            if i >= ix.attrs.len() || i >= ix.tags.len() {
                return Err(IndexError::Invalid);
            }
            let (o, l) = ix.key(i);
            push_item(buf, off, &ix.keys, o, l)?;
            attrs.push(ix.attrs[i]);
            tags.push(ix.tags[i]);
        }
        i += 1;
    }
    Ok(())
}

/// Appends the keys of the actions at the positions `found` of `ks` to `buf` and `off`, and
/// `empty` to `attrs` and `tags` for each.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires forall|j: int| 0 <= j < found.len() ==> #[trigger] found@[j] < ks.acts.len()
    ensures final(off).len() >= old(off).len()
))]
fn action_keys(
    ks: &KSchema,
    found: &Vec<usize>,
    empty: u32,
    buf: &mut Vec<u8>,
    off: &mut Vec<u32>,
    attrs: &mut Vec<u32>,
    tags: &mut Vec<u32>,
) -> Result<(), IndexError> {
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= found.len(),
            off.len() >= old(off).len(),
            forall|k: int| 0 <= k < found.len() ==> #[trigger] found@[k] < ks.acts.len(),
        decreases found.len() - j
    ))]
    while j < found.len() {
        let k = &ks.acts[found[j]].key;
        push_item(buf, off, &ks.bytes, k.o, k.n)?;
        attrs.push(empty);
        tags.push(empty);
        j += 1;
    }
    Ok(())
}

/// Appends the parent run of each entity of `ix` with data, the keys of its ancestors in `ix`,
/// and ends each run in `pst`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(off).len() >= 1
    ensures final(off).len() >= old(off).len()
))]
fn entity_parents(
    ix: &SortedIndex,
    buf: &mut Vec<u8>,
    off: &mut Vec<u32>,
    pst: &mut Vec<u32>,
) -> Result<(), IndexError> {
    let n = ix.has_data.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, n == ix.has_data.len(), off.len() >= old(off).len(), old(off).len() >= 1,
        decreases n - i
    ))]
    while i < n {
        if ix.has_data[i] {
            if i + 1 >= ix.anc_start.len() {
                return Err(IndexError::Invalid);
            }
            let a = ix.anc_start[i] as usize;
            let b = ix.anc_start[i + 1] as usize;
            if a > b || b > ix.ancs.len() {
                return Err(IndexError::Invalid);
            }
            anc_keys(ix, a, b, buf, off)?;
            push_run(off, pst)?;
        }
        i += 1;
    }
    Ok(())
}

/// Appends the keys of the entries `ix.ancs[a..b]` of `ix` to `buf` and `off`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires a <= b, b <= ix.ancs.len()
    ensures final(off).len() >= old(off).len()
))]
fn anc_keys(
    ix: &SortedIndex,
    a: usize,
    b: usize,
    buf: &mut Vec<u8>,
    off: &mut Vec<u32>,
) -> Result<(), IndexError> {
    let mut j: usize = a;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant a <= j, j <= b, b <= ix.ancs.len(), off.len() >= old(off).len(),
        decreases b - j
    ))]
    while j < b {
        let id = ix.ancs[j] as usize;
        if id >= ix.has_data.len() {
            return Err(IndexError::Invalid);
        }
        let (o, l) = ix.key(id);
        push_item(buf, off, &ix.keys, o, l)?;
        j += 1;
    }
    Ok(())
}

/// Appends the parent run of each action at the positions `found` of `ks`, the keys of its
/// schema ancestors, and ends each run in `pst`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(off).len() >= 1,
        forall|j: int| 0 <= j < found.len() ==> #[trigger] found@[j] < ks.acts.len(),
))]
fn action_parents(
    ks: &KSchema,
    found: &Vec<usize>,
    buf: &mut Vec<u8>,
    off: &mut Vec<u32>,
    pst: &mut Vec<u32>,
) -> Result<(), IndexError> {
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= found.len(),
            off.len() >= old(off).len(),
            old(off).len() >= 1,
            forall|k: int| 0 <= k < found.len() ==> #[trigger] found@[k] < ks.acts.len(),
        decreases found.len() - j
    ))]
    while j < found.len() {
        spans(&ks.bytes, &ks.acts[found[j]].ancestors, buf, off)?;
        push_run(off, pst)?;
        j += 1;
    }
    Ok(())
}

/// Appends the bytes of each span of `ss` in `bf` as one item to `buf` and `off`.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures final(off).len() >= old(off).len()
))]
fn spans(
    bf: &Vec<u8>,
    ss: &Vec<Span>,
    buf: &mut Vec<u8>,
    off: &mut Vec<u32>,
) -> Result<(), IndexError> {
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= ss.len(), off.len() >= old(off).len(),
        decreases ss.len() - j
    ))]
    while j < ss.len() {
        push_item(buf, off, bf, ss[j].o, ss[j].n)?;
        j += 1;
    }
    Ok(())
}
