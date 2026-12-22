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

//! Experimental, feature `overlay`: the glue of the entity overlay (`docs/ENTITY_OVERLAY_DESIGN.md` §5): the added entities of one
//! request are packed behind the request in its segment, written as the kernel's `KEntities`, and
//! turned into an `Overlay` by `cedarx_kernel::prepare_overlay`, which checks them and closes their
//! ancestors over the base store.
//!
//! This crate is not translated. The theorems of `KernelProofs/Overlay.lean` state what this code
//! has to produce: the records of added entity `i` at the addresses `fe.attrs[i]` and `fe.tags[i]`
//! in the request segment, the key of entity `i` as item `i` of `fe`, and its direct parents as the
//! items `fe.pst[i]..fe.pst[i+1]`.

#![cfg_attr(not(feature = "internals"), allow(dead_code))]

use std::fmt;
use std::ops::{Deref, DerefMut};

use cedarx_kernel::overlay::{OVERLAY_MAX, Overlay, OverlayError, prepare_overlay};
use cedarx_kernel::{KEntities, PValue};

use crate::arena::{ArenaBuf, PackError, pack_pfields};
use crate::authz::AuthzError;
use crate::store::{UncheckedStore, push_key};
use crate::value::{Entity, EntityUid, fill_record};

/// Experimental, as the overlay API. The reasons why the entities added to a request are
/// rejected (`AuthzError::Entities`). The `String` is the UID of the added entity as
/// `type::"id"`, with the encoded type name.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum EntitiesError {
    /// The entities passed to the kernel are not well formed. This does not occur for entities
    /// packed by this crate.
    Malformed(String),
    /// More than 16 added entities.
    TooMany,
    /// Two added entities have the same UID.
    DuplicateAdded(String),
    /// An added entity has more than 16 entries in its list of parents (duplicates counted).
    TooManyParents(String),
    /// An added entity has the UID of an entity of the store.
    InStore(String),
    /// The store has no entity with the UID of an added entity, but names that UID as an ancestor
    /// of some of its entities, and the added entity has parents. Giving the UID ancestors would
    /// change the ancestors of those entities.
    NamedByStore(String),
    /// A parent of an added entity is the UID of an added entity (itself included). An added
    /// entity below another added entity needs a new store with both.
    ParentIsAdded(String),
    /// An added entity has more than 64 distinct ancestors.
    TooManyAncestors(String),
    /// An id or an offset would not fit in 32 bits.
    TooLarge,
    /// The policy set has templates, which the overlay does not support.
    Templates,
}

impl fmt::Display for EntitiesError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EntitiesError::Malformed(u) if u.is_empty() => write!(f, "malformed added entities"),
            EntitiesError::Malformed(u) => write!(f, "malformed added entity {u}"),
            EntitiesError::TooMany => write!(f, "more than {OVERLAY_MAX} added entities"),
            EntitiesError::DuplicateAdded(u) => write!(f, "added entity {u} is given twice"),
            EntitiesError::TooManyParents(u) => write!(
                f,
                "added entity {u} has more than {} parents",
                cedarx_kernel::overlay::OVERLAY_MAX_PARENTS
            ),
            EntitiesError::InStore(u) => write!(f, "added entity {u} is an entity of the store"),
            EntitiesError::NamedByStore(u) => write!(
                f,
                "added entity {u} has parents, and the store names it as an ancestor"
            ),
            EntitiesError::ParentIsAdded(u) => write!(
                f,
                "added entity {u} has a parent that is also an added entity (or is {u} itself); \
                 the parents of an added entity must not be added entities"
            ),
            EntitiesError::TooManyAncestors(u) => write!(
                f,
                "added entity {u} has more than {} ancestors",
                cedarx_kernel::overlay::OVERLAY_MAX_ANCS
            ),
            EntitiesError::TooLarge => write!(f, "the added entities are too large"),
            EntitiesError::Templates => {
                write!(f, "entities cannot be added to a policy set with templates")
            }
        }
    }
}

impl std::error::Error for EntitiesError {}

/// The kernel values of the attributes and tags of one added entity.
#[derive(Debug, Default)]
struct Records {
    attrs: Vec<(Vec<u8>, PValue)>,
    tags: Vec<(Vec<u8>, PValue)>,
}

/// The kernel values of the records being packed, one `Records` per position in the list of added
/// entities so that a request with the same shapes as the last one reuses their buffers, and the
/// kernel's stack of field addresses.
#[derive(Debug, Default)]
pub(crate) struct PackBufs {
    recs: Vec<Records>,
    stack: Vec<u32>,
}

/// The buffers of the overlay path, kept by a `Vm` for their capacity: the added entities as
/// `prepare_overlay` takes them (`fe`), its scratch (`sc`), its result (`ov`).
#[derive(Debug)]
pub(crate) struct OvState {
    fe: KEntities,
    sc: KEntities,
    pub(crate) ov: Overlay,
    pk: PackBufs,
}

impl OvState {
    /// `prepare_overlay` again on the entities `pack_added` left in `fe`, for `examples/overlay_cost.rs`.
    #[cfg(feature = "internals")]
    pub(crate) fn reprepare(&mut self, base: &UncheckedStore) -> bool {
        prepare_overlay(base.index(), &self.fe, &mut self.sc, &mut self.ov).is_ok()
    }
}

impl Default for OvState {
    fn default() -> Self {
        let empty = || KEntities {
            buf: Vec::new(),
            off: Vec::new(),
            pst: Vec::new(),
            attrs: Vec::new(),
            tags: Vec::new(),
        };
        OvState {
            fe: empty(),
            sc: empty(),
            ov: Overlay::default(),
            pk: PackBufs::default(),
        }
    }
}

/// Owns the request arena for the length of an overlay call and cuts it back to its length at the
/// start when dropped, on every exit including an unwind. The tail of added records never outlives
/// the call.
pub(crate) struct TailGuard<'a> {
    buf: &'a mut ArenaBuf,
    len0: usize,
}

impl<'a> TailGuard<'a> {
    pub(crate) fn new(buf: &'a mut ArenaBuf) -> Self {
        let len0 = buf.data.len();
        TailGuard { buf, len0 }
    }
}

impl Deref for TailGuard<'_> {
    type Target = ArenaBuf;
    fn deref(&self) -> &ArenaBuf {
        self.buf
    }
}

impl DerefMut for TailGuard<'_> {
    fn deref_mut(&mut self) -> &mut ArenaBuf {
        self.buf
    }
}

impl Drop for TailGuard<'_> {
    fn drop(&mut self) {
        self.buf.truncate(self.len0);
    }
}

/// `type::"id"` of a UID, with the encoded type name.
fn uid_display(u: &EntityUid) -> String {
    format!("{}::{:?}", u.ty.encoded(), u.eid)
}

fn entities_error(e: OverlayError, added: &[Entity]) -> EntitiesError {
    let u = |i: u32| {
        added
            .get(i as usize)
            .map(|e| uid_display(&e.uid))
            .unwrap_or_default()
    };
    match e {
        OverlayError::Malformed => EntitiesError::Malformed(String::new()),
        OverlayError::TooMany => EntitiesError::TooMany,
        OverlayError::ShortKey(i) => EntitiesError::Malformed(u(i)),
        OverlayError::DuplicateAdded(i) => EntitiesError::DuplicateAdded(u(i)),
        OverlayError::TooManyParents(i) => EntitiesError::TooManyParents(u(i)),
        OverlayError::InBase(i) => EntitiesError::InStore(u(i)),
        OverlayError::NamedByBase(i) => EntitiesError::NamedByStore(u(i)),
        OverlayError::ParentIsAdded(i) => EntitiesError::ParentIsAdded(u(i)),
        OverlayError::TooManyAncestors(i) => EntitiesError::TooManyAncestors(u(i)),
        OverlayError::TooLarge => EntitiesError::TooLarge,
    }
}

/// Pack the attributes and tags of `added` at the end of `arena` (the request segment), write
/// them as `st.fe` as `Store::new` writes its `KEntities`, except that the parents are the direct
/// parents and the record addresses are in the request segment, and build `st.ov` over `base`.
///
/// On an error the arena may hold a tail; the caller's `TailGuard` cuts it.
pub(crate) fn pack_added(
    base: &UncheckedStore,
    arena: &mut ArenaBuf,
    added: &[Entity],
    st: &mut OvState,
) -> Result<(), AuthzError> {
    if added.len() > OVERLAY_MAX {
        return Err(AuthzError::Entities(EntitiesError::TooMany));
    }
    let OvState { fe, sc, ov, pk } = st;
    fe.buf.clear();
    fe.off.clear();
    fe.off.push(0);
    fe.pst.clear();
    fe.attrs.clear();
    fe.tags.clear();
    let ne = added.len() as u32;
    fe.pst.push(ne);
    let mut np = ne;
    for (i, e) in added.iter().enumerate() {
        #[cfg(test)]
        hook::at(i);
        push_key(
            &mut fe.buf,
            e.uid.ty.encoded().as_bytes(),
            e.uid.eid.as_bytes(),
        );
        fe.off.push(fe.buf.len() as u32);
        if pk.recs.len() <= i {
            pk.recs.resize_with(i + 1, Records::default);
        }
        let rec = &mut pk.recs[i];
        fill_record(&mut rec.attrs, &e.attrs).map_err(AuthzError::Pack)?;
        fill_record(&mut rec.tags, &e.tags).map_err(AuthzError::Pack)?;
        let a = pack_pfields(arena, &rec.attrs, 0, &mut pk.stack).map_err(AuthzError::Pack)?;
        let t = pack_pfields(arena, &rec.tags, 0, &mut pk.stack).map_err(AuthzError::Pack)?;
        fe.attrs.push(a);
        fe.tags.push(t);
        np = u32::try_from(e.parents.len())
            .ok()
            .and_then(|n| np.checked_add(n))
            .ok_or(AuthzError::Entities(EntitiesError::TooLarge))?;
        fe.pst.push(np);
    }
    if !arena.fits() {
        return Err(AuthzError::Pack(PackError::TooLarge));
    }
    for e in added {
        for p in &e.parents {
            push_key(&mut fe.buf, p.ty.encoded().as_bytes(), p.eid.as_bytes());
            fe.off.push(fe.buf.len() as u32);
        }
    }
    if fe.buf.len() > u32::MAX as usize {
        return Err(AuthzError::Entities(EntitiesError::TooLarge));
    }
    prepare_overlay(base.index(), fe, sc, ov)
        .map_err(|e| AuthzError::Entities(entities_error(e, added)))
}

/// A panic injected while packing, to test the guard.
#[cfg(test)]
pub(crate) mod hook {
    use std::cell::Cell;

    thread_local! {
        pub(crate) static PANIC_AT: Cell<Option<usize>> = const { Cell::new(None) };
    }

    pub(crate) fn at(i: usize) {
        if PANIC_AT.with(|p| p.get()) == Some(i) {
            panic!("injected panic before packing added entity {i}");
        }
    }
}

#[cfg(test)]
mod tests {
    use std::panic::{AssertUnwindSafe, catch_unwind};

    use super::*;
    use crate::arena::SEG_REQUEST;
    use crate::value::Value;

    fn ent(id: &str) -> Entity {
        Entity::new(EntityUid::parse_type("User", id)).attr("n", Value::Long(1))
    }

    /// A panic while packing the second added entity leaves the request arena at its length
    /// before the call, and so does an error and a success.
    #[test]
    fn guard_cuts_the_tail() {
        let base = UncheckedStore::new([ent("a")]).unwrap();
        let mut arena = ArenaBuf::new(SEG_REQUEST);
        arena.push_int(7);
        let len0 = arena.data.len();
        let mut st = OvState::default();
        let added = [ent("x"), ent("y")];

        hook::PANIC_AT.with(|p| p.set(Some(1)));
        let r = catch_unwind(AssertUnwindSafe(|| {
            let mut g = TailGuard::new(&mut arena);
            let _ = pack_added(&base, &mut g, &added, &mut st);
        }));
        hook::PANIC_AT.with(|p| p.set(None));
        assert!(r.is_err());
        assert_eq!(arena.data.len(), len0);

        {
            let mut g = TailGuard::new(&mut arena);
            pack_added(&base, &mut g, &added, &mut st).unwrap();
            assert!(g.data.len() > len0);
        }
        assert_eq!(arena.data.len(), len0);

        {
            let mut g = TailGuard::new(&mut arena);
            let dup = [ent("x"), ent("x")];
            let e = pack_added(&base, &mut g, &dup, &mut st).unwrap_err();
            assert_eq!(
                e,
                AuthzError::Entities(EntitiesError::DuplicateAdded("User::\"x\"".into()))
            );
            assert!(g.data.len() > len0);
        }
        assert_eq!(arena.data.len(), len0);
    }
}
