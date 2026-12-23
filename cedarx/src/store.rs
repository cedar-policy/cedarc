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

//! The packed entity store: every attribute and tag value packed once into the
//! store segment by the kernel's packers, and an index from UID key bytes to
//! entity data, the kernel's [`SortedIndex`] (sorted keys, binary search).

#![cfg_attr(not(feature = "internals"), allow(dead_code))]

use cedarx_kernel::{AddError, IndexError, KSchema, PValue, SortedIndex};
use cedarx_kernel::{KEntities, build_index};

use crate::arena::{ArenaBuf, PackError, SEG_STORE, le_u32, le_u64, pack_pfields};
use std::collections::BTreeSet;

use crate::value::{Entity, EntityTypeName, EntityUid, fill_record};

/// A packed entity store. Immutable once built, so it can be shared between
/// threads (`&UncheckedStore` or `Arc<UncheckedStore>`) while each thread runs its own
/// [`crate::Vm`].
#[derive(Clone, Debug)]
pub struct UncheckedStore {
    pub(crate) arena: ArenaBuf,
    /// One entry per UID, sorted by key bytes (`arena::uid_key`): every
    /// entity of the store, and every UID that only occurs as a parent. The id
    /// of a UID is its position.
    index: SortedIndex,
}

/// The entities of a store being built: their attributes and tags packed in
/// `arena`, their keys (`uid_key_bytes`) written straight into two buffers,
/// one for the entities and one for the parents, which `finish` hands to the
/// kernel's `build_index` as one `KEntities`.
///
/// For each entity: write its key into `ekeys` and call `end_key`, write the
/// key of each parent into `pkeys` and call `end_parent`, in any order, then
/// call `end_entity` with its attributes and tags.
pub(crate) struct StoreBuilder {
    arena: ArenaBuf,
    pub(crate) ekeys: Vec<u8>,
    eoff: Vec<u32>,
    pub(crate) pkeys: Vec<u8>,
    poff: Vec<u32>,
    /// The number of parents before each entity, and in all.
    pcount: Vec<u32>,
    attrs: Vec<u32>,
    tags: Vec<u32>,
    st: Vec<u32>,
}

/// Append the key (`uid_key_bytes`) of the UID with the encoded type name
/// `ty` and the id `eid` to `out`.
pub(crate) fn push_key(out: &mut Vec<u8>, ty: &[u8], eid: &[u8]) {
    out.extend_from_slice(&(ty.len() as u32).to_le_bytes());
    out.extend_from_slice(ty);
    out.extend_from_slice(&(eid.len() as u32).to_le_bytes());
    out.extend_from_slice(eid);
}

impl StoreBuilder {
    pub(crate) fn new() -> Self {
        StoreBuilder {
            arena: ArenaBuf::new(SEG_STORE),
            ekeys: Vec::new(),
            eoff: vec![0],
            pkeys: Vec::new(),
            poff: vec![0],
            pcount: vec![0],
            attrs: Vec::new(),
            tags: Vec::new(),
            st: Vec::new(),
        }
    }

    /// The key of the current entity is written to `ekeys`.
    pub(crate) fn end_key(&mut self) {
        self.eoff.push(self.ekeys.len() as u32);
    }

    /// The key of a parent of the current entity is written to `pkeys`.
    pub(crate) fn end_parent(&mut self) {
        self.poff.push(self.pkeys.len() as u32);
    }

    /// The current entity has the attributes and tags `attrs` and `tags`
    /// (sorted by key); its key and its parents are written.
    pub(crate) fn end_entity(
        &mut self,
        attrs: &Vec<(Vec<u8>, PValue)>,
        tags: &Vec<(Vec<u8>, PValue)>,
    ) -> Result<(), PackError> {
        let a = pack_pfields(&mut self.arena, attrs, 0, &mut self.st)?;
        let t = pack_pfields(&mut self.arena, tags, 0, &mut self.st)?;
        self.attrs.push(a);
        self.tags.push(t);
        self.pcount.push((self.poff.len() - 1) as u32);
        Ok(())
    }

    /// The store: the kernel's `build_index` builds the index and checks
    /// it.
    pub(crate) fn finish(self) -> Result<UncheckedStore, PackError> {
        let ne = self.attrs.len();
        assert_eq!(self.eoff.len(), ne + 1, "one key per entity");
        let shift = self.ekeys.len() as u32;
        let mut buf = Vec::with_capacity(self.ekeys.len() + self.pkeys.len());
        buf.extend_from_slice(&self.ekeys);
        buf.extend_from_slice(&self.pkeys);
        let mut off = self.eoff.clone();
        off.extend(self.poff[1..].iter().map(|o| o + shift));
        let pst = self.pcount.iter().map(|c| ne as u32 + c).collect();
        let fe = KEntities {
            buf,
            off,
            pst,
            attrs: self.attrs,
            tags: self.tags,
        };
        let index = build_index(fe).map_err(|err| match err {
            IndexError::DuplicateEntity(k) => {
                let k = k as usize;
                let (a, b) = (self.eoff[k] as usize, self.eoff[k + 1] as usize);
                PackError::DuplicateEntity(key_display(&self.ekeys[a..b]))
            }
            IndexError::TooLarge => PackError::TooLarge,
            // UID keys have at least 8 bytes, and the checks hold on the
            // index the kernel builds.
            IndexError::ShortKey | IndexError::Invalid => PackError::IndexInvariant,
        })?;
        Ok(UncheckedStore {
            arena: self.arena,
            index,
        })
    }
}

impl UncheckedStore {
    /// The store of the store segment `seg` and the entities `fe` that the
    /// kernel's `load_entities` returns: `build_index` builds the index and
    /// checks it. A duplicate entity is reported by its position.
    pub(crate) fn from_loaded(seg: Vec<u8>, fe: KEntities) -> Result<UncheckedStore, PackError> {
        let index = build_index(fe).map_err(|err| match err {
            IndexError::DuplicateEntity(k) => PackError::DuplicateEntity(format!("number {k}")),
            IndexError::TooLarge => PackError::TooLarge,
            IndexError::ShortKey | IndexError::Invalid => PackError::IndexInvariant,
        })?;
        Ok(UncheckedStore {
            arena: ArenaBuf::from_vec(SEG_STORE, seg),
            index,
        })
    }

    /// Pack `entities`. Ancestors are the transitive closure of the given
    /// parents; a parent that is not itself an entity of the store has no
    /// parents. A UID may appear as at most one entity.
    ///
    /// The attributes and tags are packed in the order of `entities`, then the
    /// kernel's `build_index` builds the index (hashing, sorting,
    /// deduplication, the ancestor closure) and checks it
    /// (`KernelProofs/IndexBuild.lean`).
    pub fn new(entities: impl IntoIterator<Item = Entity>) -> Result<UncheckedStore, PackError> {
        let mut b = StoreBuilder::new();
        // The kernel values of the attributes or tags of an entity are reused.
        let (mut attrs, mut tags) = (Vec::new(), Vec::new());
        for e in entities {
            push_key(
                &mut b.ekeys,
                e.uid.ty.encoded().as_bytes(),
                e.uid.eid.as_bytes(),
            );
            b.end_key();
            for p in &e.parents {
                push_key(&mut b.pkeys, p.ty.encoded().as_bytes(), p.eid.as_bytes());
                b.end_parent();
            }
            fill_record(&mut attrs, &e.attrs)?;
            fill_record(&mut tags, &e.tags)?;
            b.end_entity(&attrs, &tags)?;
        }
        b.finish()
    }

    /// Adds to the store the schema actions of `ks` that it names as parents and lacks, and packs
    /// a record with no fields at the end of its arena, the attribute and tag record of every
    /// schema action (`cedarx_kernel::add_parent_actions`). Returns the store and the address of
    /// that record.
    pub(crate) fn add_parent_actions(
        mut self,
        ks: &KSchema,
    ) -> Result<(UncheckedStore, u32), PackError> {
        let (index, empty) =
            cedarx_kernel::add_parent_actions(ks, &mut self.arena.data, self.index).map_err(
                |err| match err {
                    AddError::Pack(e) => PackError::from(e),
                    AddError::Index(IndexError::DuplicateEntity(k)) => {
                        PackError::DuplicateEntity(format!("number {k}"))
                    }
                    AddError::Index(IndexError::TooLarge) => PackError::TooLarge,
                    AddError::Index(IndexError::ShortKey | IndexError::Invalid) => {
                        PackError::IndexInvariant
                    }
                },
            )?;
        self.index = index;
        Ok((self, empty))
    }

    /// The ancestors of `uid`: the entries the index lists for it, which are the transitive
    /// closure of its parents. Empty for a UID that is not in the index, the same meaning as in
    /// the hierarchy check of a sliced set (`slice_hier_matches`). The keys of the index are UID
    /// keys; a key that is not one gives `PackError::IndexInvariant` and no partial set.
    pub fn ancestors(&self, uid: &EntityUid) -> Result<BTreeSet<EntityUid>, PackError> {
        let ix = &self.index;
        let mut key = Vec::new();
        push_key(&mut key, uid.ty.encoded().as_bytes(), uid.eid.as_bytes());
        let Some(i) = ix.find(&key, 0, key.len()) else {
            return Ok(BTreeSet::new());
        };
        let i = i as usize;
        let (a, b) = (ix.anc_start[i] as usize, ix.anc_start[i + 1] as usize);
        ix.ancs[a..b]
            .iter()
            .map(|&id| {
                let k =
                    &ix.keys[ix.starts[id as usize] as usize..ix.starts[id as usize + 1] as usize];
                uid_of_key(k).ok_or(PackError::IndexInvariant)
            })
            .collect()
    }

    /// Whether the store holds the entity of this key (`uid_key_bytes`), with its data.
    pub(crate) fn holds_key(&self, key: &Vec<u8>) -> bool {
        let ix = &self.index;
        ix.find(key, 0, key.len())
            .is_some_and(|j| ix.has_data[j as usize])
    }

    /// The number of entities with data.
    pub fn len(&self) -> usize {
        self.index.has_data.iter().filter(|&&d| d).count()
    }

    /// The number of index entries (entities with data, and UIDs only named), in constant time.
    pub(crate) fn entries(&self) -> usize {
        self.index.has_data.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Size in bytes of the store segment.
    pub fn arena_size(&self) -> usize {
        self.arena.data.len()
    }

    pub(crate) fn index(&self) -> &SortedIndex {
        &self.index
    }
}

/// The UID of a UID key (`uid_key_bytes`: `[u32 tlen][type][u32 elen][eid]`); `None` if `k` is
/// not one.
pub(crate) fn uid_of_key(k: &[u8]) -> Option<EntityUid> {
    let n = |o: usize| le_u32(k, o).map(|w| w as usize);
    let t = n(0)?;
    let ty = String::from_utf8_lossy(k.get(4..4 + t)?).into_owned();
    let eid = String::from_utf8_lossy(k.get(8 + t..8 + t + n(4 + t)?)?).into_owned();
    Some(EntityUid::new(EntityTypeName::from_encoded(ty), eid))
}

/// `uid_of_key`, for a key of an index, which is a UID key: the store loaders write UID keys
/// (`uid_key_bytes`, the kernel's `load_entities`). Another key gives a UID with an empty type
/// and its bytes as id.
pub(crate) fn index_uid(k: &[u8]) -> EntityUid {
    uid_of_key(k).unwrap_or_else(|| {
        EntityUid::new(
            EntityTypeName::from_encoded(String::new()),
            format!("{k:?}"),
        )
    })
}

/// The schema's actions for a checked run: the compiled schema's tables, and the address of a
/// record with no fields in the store segment. A kernel call on a store `E` with `Some(acts)`
/// runs on `cedarx_kernel::WithActions` over `E` ([`with_actions`]).
#[derive(Clone, Copy)]
pub(crate) struct Acts<'a> {
    pub(crate) ks: &'a cedarx_kernel::KSchema,
    pub(crate) empty: u32,
}

/// `$body` with `$e` bound to the entities `$base` (a reference to an `Entities`) or, with
/// `$acts = Some(t)`, to `WithActions` over `$base` with the ids of `$base` below `$nbase`.
/// The body is written once and compiled for both types.
macro_rules! with_actions {
    ($acts:expr, $nbase:expr, $base:expr, |$e:ident| $body:expr) => {
        match $acts {
            None => {
                let $e = $base;
                $body
            }
            Some(t) => {
                let w = cedarx_kernel::WithActions {
                    inner: $base,
                    ks: t.ks,
                    nbase: $nbase,
                    empty: t.empty,
                };
                let $e = &w;
                $body
            }
        }
    };
}
pub(crate) use with_actions;

/// The UID of a UID key (`uid_key_bytes`) in Cedar syntax, or the bytes of another key.
fn key_display(k: &[u8]) -> String {
    match uid_of_key(k) {
        Some(u) => u.to_string(),
        None => format!("{k:?}"),
    }
}

impl UncheckedStore {
    /// A rendering of the store that does not depend on the order in which
    /// the entities, set elements and values were packed: per index entry (in
    /// key order), its key, its attributes and tags (set elements sorted), and
    /// its ancestors. Two stores of the same entities have the same rendering.
    /// For tests: it indexes the arena without checks, as the packer wrote it.
    #[doc(hidden)]
    pub fn canonical(&self) -> Vec<String> {
        let ix = &self.index;
        let d = &self.arena.data;
        fn render(d: &[u8], a: u32, out: &mut String) {
            let u32_at = |o: usize| le_u32(d, o).unwrap_or(0);
            let o = (a & cedarx_kernel::OFF_MASK) as usize;
            match d[o] {
                cedarx_kernel::TAG_BOOL => {
                    out.push_str(if d[o + 1] != 0 { "true" } else { "false" })
                }
                t @ (cedarx_kernel::TAG_INT
                | cedarx_kernel::TAG_DEC
                | cedarx_kernel::TAG_DT
                | cedarx_kernel::TAG_DUR) => {
                    let i = le_u64(d, o + 1).unwrap_or(0) as i64;
                    let k = match t {
                        cedarx_kernel::TAG_INT => "",
                        cedarx_kernel::TAG_DEC => "decimal",
                        cedarx_kernel::TAG_DT => "datetime",
                        _ => "duration",
                    };
                    out.push_str(&format!("{k}{i}"))
                }
                cedarx_kernel::TAG_STR => {
                    let n = u32_at(o + 1) as usize;
                    out.push_str(&format!("{:?}", &d[o + 5..o + 5 + n]));
                }
                cedarx_kernel::TAG_UID => {
                    let t = u32_at(o + 1) as usize;
                    let e = u32_at(o + 5 + t) as usize;
                    out.push_str(&format!(
                        "uid({:?},{:?})",
                        &d[o + 5..o + 5 + t],
                        &d[o + 9 + t..o + 9 + t + e]
                    ));
                }
                cedarx_kernel::TAG_IP => out.push_str(&format!("ip{:?}", &d[o + 1..o + 19])),
                cedarx_kernel::TAG_SET => {
                    let n = u32_at(o + 1) as usize;
                    let mut es: Vec<String> = (0..n)
                        .map(|i| {
                            let mut s = String::new();
                            render(d, u32_at(o + 5 + 4 * i), &mut s);
                            s
                        })
                        .collect();
                    es.sort();
                    out.push_str(&format!("[{}]", es.join(",")));
                }
                _ => {
                    let n = u32_at(o + 1) as usize;
                    out.push('{');
                    for i in 0..n {
                        render(d, u32_at(o + 5 + 8 * i), out);
                        out.push(':');
                        render(d, u32_at(o + 9 + 8 * i), out);
                        out.push(',');
                    }
                    out.push('}');
                }
            }
        }
        (0..ix.has_data.len())
            .map(|i| {
                let key = &ix.keys[ix.starts[i] as usize..ix.starts[i + 1] as usize];
                let mut s = format!("{key:?} ");
                if ix.has_data[i] {
                    render(d, ix.attrs[i], &mut s);
                    s.push(' ');
                    render(d, ix.tags[i], &mut s);
                }
                let ancs = &ix.ancs[ix.anc_start[i] as usize..ix.anc_start[i + 1] as usize];
                let mut ancs = ancs.to_vec();
                ancs.sort();
                s.push_str(&format!(" {ancs:?}"));
                s
            })
            .collect()
    }
}

impl PartialEq for UncheckedStore {
    /// The same store segment and the same index.
    fn eq(&self, other: &UncheckedStore) -> bool {
        self.arena.data == other.arena.data && self.index == other.index
    }
}

/// The lookups of the entity index that `UncheckedStore` and `Hinted` call: the kernel's, or, with
/// the feature `turbo`, the versions of `cedarx_kernel::turbo::index`, which have the same contracts
/// in Verus (`kernel/src/turbo`). This module is the only place that chooses.
#[cfg(not(feature = "turbo"))]
mod lookup {
    use cedarx_kernel::{Entities, SortedIndex};

    #[inline(always)]
    pub(super) fn entity(ix: &SortedIndex, a: u32, s: &Vec<u8>, o: usize, n: usize) -> Option<u32> {
        ix.entity(a, s, o, n)
    }

    #[inline(always)]
    pub(super) fn entity_hint(
        ix: &SortedIndex,
        hint: u32,
        s: &Vec<u8>,
        o: usize,
        n: usize,
    ) -> Option<u32> {
        ix.entity_hint(hint, s, o, n)
    }

    #[inline(always)]
    pub(super) fn is_ancestor(ix: &SortedIndex, id: u32, s: &Vec<u8>, o: usize, n: usize) -> bool {
        ix.is_ancestor(id, s, o, n)
    }
}

#[cfg(feature = "turbo")]
mod lookup {
    use cedarx_kernel::SortedIndex;
    use cedarx_kernel::turbo::index;

    #[inline(always)]
    pub(super) fn entity(
        ix: &SortedIndex,
        _a: u32,
        s: &Vec<u8>,
        o: usize,
        n: usize,
    ) -> Option<u32> {
        index::entity(ix, s, o, n)
    }

    #[inline(always)]
    pub(super) fn entity_hint(
        ix: &SortedIndex,
        hint: u32,
        s: &Vec<u8>,
        o: usize,
        n: usize,
    ) -> Option<u32> {
        index::entity_hint(ix, hint, s, o, n)
    }

    #[inline(always)]
    pub(super) fn is_ancestor(ix: &SortedIndex, id: u32, s: &Vec<u8>, o: usize, n: usize) -> bool {
        index::anc_find(ix, id, s, o, n)
    }
}

impl cedarx_kernel::Entities for UncheckedStore {
    #[inline]
    fn entity(&self, a: u32, s: &Vec<u8>, o: usize, n: usize) -> Option<u32> {
        lookup::entity(&self.index, a, s, o, n)
    }

    #[inline]
    fn attrs(&self, id: u32) -> u32 {
        self.index.attrs(id)
    }

    #[inline]
    fn tags(&self, id: u32) -> u32 {
        self.index.tags(id)
    }

    #[inline]
    fn is_ancestor(&self, id: u32, s: &Vec<u8>, o: usize, n: usize) -> bool {
        lookup::is_ancestor(&self.index, id, s, o, n)
    }

    #[inline]
    fn large(&self) -> bool {
        self.index.large()
    }
}

/// The entries of the table of hints a `Vm`(crate::Vm) keeps for [`Hinted`].
pub(crate) const HINTS: usize = 61;

/// The hints of a [`Hinted`] store: for each residue of an address modulo [`HINTS`], the
/// entity that the last lookup of an address with that residue found.
#[derive(Debug)]
pub(crate) struct HintTable([std::cell::Cell<u32>; HINTS]);

impl Default for HintTable {
    fn default() -> Self {
        HintTable(std::array::from_fn(|_| std::cell::Cell::new(0)))
    }
}

/// A `UncheckedStore` for the runs of one thread, with the table of hints of its `Vm`. A program
/// that reads `resource.owner` in each of its policies looks up the same UID, at the same
/// address, again and again; the table makes each lookup after the first one a single
/// comparison of the key in place of a binary search.
///
/// The kernel's `SortedIndex::entity_hint` takes the hint as a position to try first and
/// returns what `entity` returns without one (the keys are strictly increasing, so an entry
/// with the key bytes is the one `find` returns; `KernelProofs/Index.lean`,
/// `entity_hint_spec`). So the table is not trusted: it can hold any numbers, and `Hinted`
/// only has to return what `entity_hint` returned, as `impl Entities for UncheckedStore` has to. It uses interior mutability, so it is `!Sync`; a
/// `Hinted` lives for one call.
pub(crate) struct Hinted<'a> {
    pub(crate) store: &'a UncheckedStore,
    pub(crate) hints: &'a HintTable,
}

impl cedarx_kernel::Entities for Hinted<'_> {
    #[inline]
    fn entity(&self, a: u32, s: &Vec<u8>, o: usize, n: usize) -> Option<u32> {
        let h = &self.hints.0[(a % HINTS as u32) as usize];
        let r = lookup::entity_hint(&self.store.index, h.get(), s, o, n);
        if let Some(id) = r {
            h.set(id);
        }
        r
    }

    #[inline]
    fn attrs(&self, id: u32) -> u32 {
        self.store.index.attrs(id)
    }

    #[inline]
    fn tags(&self, id: u32) -> u32 {
        self.store.index.tags(id)
    }

    #[inline]
    fn is_ancestor(&self, id: u32, s: &Vec<u8>, o: usize, n: usize) -> bool {
        lookup::is_ancestor(&self.store.index, id, s, o, n)
    }

    #[inline]
    fn large(&self) -> bool {
        self.store.index.large()
    }
}

/// A `UncheckedStore` for the runs of one thread with the memos of
/// `cedarx_kernel::turbo::memo`: the entity of each UID looked up in a run, the entity of the
/// principal and of the resource on first use, and the ancestor tests of a run. The kernel reads
/// its store through `&self`, so the `Vm`'s memo is held in a `Cell` as a `&mut`: a lookup takes
/// it out, calls the verified `Memo` method, which takes `&mut self`, and puts it back. There is
/// no borrow flag. The `Cell` is empty only inside a lookup; a lookup that finds it empty (which
/// cannot happen, the kernel does not call the store from a lookup) does the plain search, which
/// returns the same answer. Each run starts with `Memo::begin`.
///
/// This is glue and is not verified: the memo functions are called with the segment of the
/// address (the glue checks the segment by identity and passes only addresses of the store and
/// request segments, as the memo requires) and with the key range that `uid_key` returns for
/// it, as `Entities::entity` documents.
#[cfg(feature = "turbo-memo")]
pub(crate) struct Memoized<'a> {
    pub(crate) store: &'a UncheckedStore,
    pub(crate) rq: &'a Vec<u8>,
    pub(crate) memo: std::cell::Cell<Option<&'a mut cedarx_kernel::turbo::memo::Memo>>,
}

#[cfg(feature = "turbo-memo")]
impl Memoized<'_> {
    /// The segment of the memoizable address `a`: the store's or the request's.
    #[inline(always)]
    fn static_seg(&self, a: u32) -> &Vec<u8> {
        if a >> cedarx_kernel::SEG_SHIFT == 0 {
            &self.store.arena.data
        } else {
            self.rq
        }
    }
}

#[cfg(feature = "turbo-memo")]
impl cedarx_kernel::Entities for Memoized<'_> {
    #[inline]
    fn entity(&self, a: u32, s: &Vec<u8>, o: usize, n: usize) -> Option<u32> {
        let ix = &self.store.index;
        if a >> cedarx_kernel::SEG_SHIFT <= 1 && std::ptr::eq(s, self.static_seg(a)) {
            match self.memo.take() {
                Some(m) => {
                    let r = m.entity(ix, &self.store.arena.data, self.rq, a, s, o, n);
                    self.memo.set(Some(m));
                    r
                }
                None => cedarx_kernel::turbo::index::entity(ix, s, o, n),
            }
        } else {
            cedarx_kernel::turbo::index::entity(ix, s, o, n)
        }
    }

    #[inline]
    fn attrs(&self, id: u32) -> u32 {
        self.store.index.attrs(id)
    }

    #[inline]
    fn tags(&self, id: u32) -> u32 {
        self.store.index.tags(id)
    }

    /// `is_ancestor` gets no address, only the key range `o` of the UID at `a`, whose segment
    /// is the store's or the request's if `s` is that `Vec`: then `a` is rebuilt from the
    /// segment and the offset (`o = off(a) + 1`, as `uid_key` returns it).
    #[inline]
    fn is_ancestor(&self, id: u32, s: &Vec<u8>, o: usize, n: usize) -> bool {
        let ix = &self.store.index;
        let seg = if std::ptr::eq(s, &self.store.arena.data) {
            0u32
        } else if std::ptr::eq(s, self.rq) {
            1u32
        } else {
            return cedarx_kernel::turbo::index::anc_find(ix, id, s, o, n);
        };
        if o == 0 || o > cedarx_kernel::SEG_MAX {
            return cedarx_kernel::turbo::index::anc_find(ix, id, s, o, n);
        }
        let a = seg << cedarx_kernel::SEG_SHIFT | (o as u32 - 1);
        match self.memo.take() {
            Some(m) => {
                let r = m.is_ancestor(ix, &self.store.arena.data, self.rq, id, a, s, o, n);
                self.memo.set(Some(m));
                r
            }
            None => cedarx_kernel::turbo::index::anc_find(ix, id, s, o, n),
        }
    }

    /// The memo answers the principal's and the resource's lookups after the first, so
    /// `exec_prog` does not look them up before the run.
    #[inline]
    fn large(&self) -> bool {
        false
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn key_display_of_a_short_key() {
        assert_eq!(super::key_display(&[1, 0]), "[1, 0]");
        assert_eq!(super::key_display(&[9, 0, 0, 0, b'a']), "[9, 0, 0, 0, 97]");
        let k = [1, 0, 0, 0, b'T', 1, 0, 0, 0, b'x'];
        assert_eq!(super::key_display(&k), "T::\"x\"");
    }

    use std::collections::{BTreeMap, BTreeSet};

    use cedarx_kernel::Entities;

    use super::*;
    use crate::arena::uid_key_bytes;
    use crate::value::{EntityTypeName, EntityUid};

    fn uid(ty: &str, eid: &str) -> EntityUid {
        EntityUid::new(EntityTypeName::parse(ty), eid)
    }

    fn key(u: &EntityUid) -> Vec<u8> {
        uid_key_bytes(u.ty.encoded().as_bytes(), u.eid.as_bytes())
    }

    /// Lookups agree with a direct model, on UIDs whose keys share their
    /// fingerprint (same last 8 bytes) and length, on parents that are not
    /// entities, and on a cycle.
    #[test]
    fn index_lookups() {
        let tys = ["A", "B", "Long::Type::Name"];
        let eids = ["x", "a12345678", "b12345678", "", "12345678", "ab12345678"];
        let mut uids = Vec::new();
        for t in tys {
            for e in eids {
                uids.push(uid(t, e));
            }
        }
        // Entities: every other UID; parent `k` of entity `j` is UID
        // `(3 * j + k) % len`, so some parents are not entities, and the
        // parent relation has cycles.
        let mut parents: BTreeMap<EntityUid, Vec<EntityUid>> = BTreeMap::new();
        let mut es = Vec::new();
        for (j, u) in uids.iter().enumerate().filter(|(j, _)| j % 2 == 0) {
            let ps: Vec<EntityUid> = (1..3)
                .map(|k| uids[(3 * j + k) % uids.len()].clone())
                .collect();
            let mut e = Entity::new(u.clone());
            for p in &ps {
                e = e.parent(p.clone());
            }
            parents.insert(u.clone(), ps);
            es.push(e);
        }
        let store = UncheckedStore::new(es).unwrap();
        assert_eq!(store.len(), parents.len());
        let closure = |u: &EntityUid| -> BTreeSet<EntityUid> {
            let mut seen = BTreeSet::new();
            let mut stack: Vec<EntityUid> = parents[u].clone();
            while let Some(p) = stack.pop() {
                if seen.insert(p.clone())
                    && let Some(ps) = parents.get(&p)
                {
                    stack.extend(ps.iter().cloned());
                }
            }
            seen
        };
        let mut ids = BTreeSet::new();
        for u in &uids {
            let k = key(u);
            // At an offset, to check that `o` is honored.
            let mut s = vec![0xAA; 3];
            s.extend_from_slice(&k);
            s.push(0xAA);
            let r = store.entity(0, &s, 3, k.len());
            assert_eq!(r.is_some(), parents.contains_key(u), "{u:?}");
            // A hint, right, wrong or out of range, does not change the answer, and the
            // `Hinted` store keeps answering the same as the hints fill up.
            let hints = HintTable::default();
            let hinted = Hinted {
                store: &store,
                hints: &hints,
            };
            for hint in [0, 1, 2, 5, 6, u32::MAX, r.unwrap_or(0)] {
                assert_eq!(
                    store.index.entity_hint(hint, &s, 3, k.len()),
                    r,
                    "{u:?} {hint}"
                );
            }
            for _ in 0..2 {
                assert_eq!(hinted.entity(0, &s, 3, k.len()), r, "{u:?}");
            }
            let Some(id) = r else { continue };
            assert!(ids.insert(id));
            let anc = closure(u);
            for v in &uids {
                let kv = key(v);
                assert_eq!(
                    store.is_ancestor(id, &kv, 0, kv.len()),
                    anc.contains(v),
                    "{u:?} {v:?}"
                );
            }
            let absent = key(&uid("C", "x"));
            assert!(!store.is_ancestor(id, &absent, 0, absent.len()));
        }
        let absent = key(&uid("A", "y2345678"));
        assert_eq!(store.entity(0, &absent, 0, absent.len()), None);
        // A range that is not a UID key, or not in the vector, is not found.
        assert_eq!(store.entity(0, &absent, 0, 3), None);
        assert_eq!(store.entity(0, &absent, 1, absent.len()), None);
    }

    #[test]
    fn duplicate_entity() {
        let e = || Entity::new(uid("A", "a12345678"));
        assert!(matches!(
            UncheckedStore::new([e(), Entity::new(uid("B", "a12345678")), e()]),
            Err(PackError::DuplicateEntity(_))
        ));
    }
}
