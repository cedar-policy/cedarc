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

//! The schema's action entities as a fallback of a store, and the check of a store against the
//! compiled schema ([`check_store`]). A schema action is an entity with no attributes, no tags,
//! and the schema's ancestors (cedar-policy adds them so when it reads entities with a schema;
//! cedar-spec's `actionSchemaEntryToEntityData`). [`WithActions`] returns the entity of the
//! action table of the compiled schema for a lookup that misses `inner`. `check_store` accepts a
//! store whose action entities have, once closed over the schema's action hierarchy, the schema's
//! ancestors, and then clears the data flag of these entities, so that the VM run on
//! `WithActions` over the checked store reads every schema action from the table. A UID that is
//! neither in `inner` nor a schema action stays a miss.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use alloc::vec::Vec;

use crate::exec::{Entities, Vars};
use crate::index::SortedIndex;
use crate::mem::{SEG_REQUEST, SEG_SHIFT, TAG_UID, off, tag_at, uid_key};
#[cfg(verus_keep_ghost)]
use crate::mem::{spec_off, spec_uid_len};
use crate::pack::{LayoutError, PValue, pack_record_in};
use crate::schema::{KSchema, Span, check_entities_closed, find_action_sorted, key_in};
#[cfg(verus_keep_ghost)]
use crate::schema::{spec_key_in, spec_key_is};
#[cfg(verus_keep_ghost)]
use crate::slice::hier_var_ok;
use crate::slice::{Pin, SliceFix, hier_var_matches};

/// The store `inner` with the actions of `ks` that it lacks. The ids of `inner` are below
/// `nbase`; the action at position `x` of `ks.acts` has the id `nbase + x`. `empty` is the
/// address of a record with no fields, which is the attribute and tag record of every action
/// read from the table. The caller guarantees both. After [`check_store`], no entity of `inner`
/// is an action of `ks`, so every action of `ks` is read from the table.
pub struct WithActions<'a, E: Entities> {
    pub inner: &'a E,
    pub ks: &'a KSchema,
    pub nbase: u32,
    pub empty: u32,
}

impl<'a, E: Entities> Entities for WithActions<'a, E> {
    /// Searches `inner` first, then the action table of `ks` (`table_id`).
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

/// Computes `slice::slice_hier_matches` on the hierarchy of `WithActions` over the index `ix` of a
/// checked store: 0 if, for every fixed variable of `fx`, the entity of the request `rq`
/// (variable addresses `vars`) has exactly the ancestors that `pin` lists, otherwise 1, 2 or 3
/// for the first fixed variable that differs, in the order principal, action, resource. A UID
/// that is an action of the schema has its schema ancestors (after [`check_store`], no entry of
/// `ix` with data is a schema action); any other UID has its ancestors in `ix`.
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

/// The errors of [`check_store`].
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum StoreError {
    /// The empty record does not fit in the store segment.
    Layout(LayoutError),
    /// An entry of the index with entity data fails
    /// [`check_entity_closed`](crate::schema::check_entity_closed).
    Entities,
}

/// Packs a record with no fields at the end of the store segment `bf`, checks the store of the
/// index `ix` with [`check_entities_closed`], and clears the data flag of every entry of `ix`
/// whose key is an action of `ks` (`drop_actions`). Returns the address of the empty record.
/// Returns `Err(StoreError::Layout)` if the record does not fit in `bf`, and
/// `Err(StoreError::Entities)` if the check fails; `ix` is then unchanged.
///
/// After `check_store` returns `Ok(empty)`, no entry of `ix` with data is an action of `ks`, so
/// [`WithActions`] over the store, with `empty`, reads every action of `ks` from the action table.
///
/// In the Lean spec, the store that `WithActions` then represents is `addActions cs es`, where
/// `es` is the store before the check and `cs` the compiled schema. This is proved on the Aeneas
/// translation by `CedarxProofs.StoreCheck.check_store_sound`.
pub fn check_store(
    ks: &KSchema,
    bf: &mut Vec<u8>,
    ix: &mut SortedIndex,
) -> Result<u32, StoreError> {
    let fs: Vec<(Vec<u8>, PValue)> = Vec::new();
    let mut st: Vec<u32> = Vec::new();
    let empty = match pack_record_in(bf, 0, &fs, 0, &mut st) {
        Ok(a) => a,
        Err(e) => return Err(StoreError::Layout(e)),
    };
    if !check_entities_closed(ks, bf, ix) {
        return Err(StoreError::Entities);
    }
    drop_actions(ks, ix);
    Ok(empty)
}

/// Clears the data flag of every entry of `ix` with data whose key is an action of `ks`
/// (`find_action_sorted`). The keys, the ancestor runs and the other entries are unchanged.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(ix).has_data.len() == old(ix).has_data.len()
))]
fn drop_actions(ks: &KSchema, ix: &mut SortedIndex) {
    let n = ix.has_data.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n, n == ix.has_data.len(), n == old(ix).has_data.len(),
        decreases n - i
    ))]
    while i < n {
        if ix.has_data[i] {
            let (o, l) = ix.key(i);
            let f = match find_action_sorted(ks, &ix.keys, o, l) {
                Some(_) => true,
                None => false,
            };
            if f {
                ix.has_data[i] = false;
            }
        }
        i += 1;
    }
}
